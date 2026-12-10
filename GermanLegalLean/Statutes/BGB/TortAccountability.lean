import GermanLegalLean.Statutes.BGB.TortSpecialGrounds

namespace GermanLegalLean.BGB.TortAccountability

open TortFoundations TortSpecialGrounds
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open SuretyAgreement (fact gap)

abbrev unconsciousSource := "bgb.827.1.unconsciousness-at-conduct-excludes-accountability"
abbrev mentalConditionSource := "bgb.827.1.pathological-disorder-excluding-free-volition-excludes-accountability"
abbrev intoxicationSource := "bgb.827.2.self-induced-temporary-intoxication-attributes-negligence"
abbrev noFaultIntoxicationSource := "bgb.827.2.no-accountability-if-incapacitated-by-intoxicant-without-fault"
abbrev underSevenSource := "bgb.828.1.1.damage-caused-before-seventh-birthday-excludes-accountability"
abbrev youngTrafficSource := "bgb.828.2.1.traffic-accident-at-age-seven-to-nine-excludes-accountability"
abbrev deliberateInjurySource := "bgb.828.2.2.intentional-injury-removes-the-traffic-exception"
abbrev noInsightSource := "bgb.828.3.1.absent-requisite-insight-in-a-minor-excludes-accountability"

structure StateAtConduct where
  incident : IncidentKey
  conductAt : Tick
  unconscious : Evidence := .unknown
  pathologicalDisturbance : Evidence := .unknown
  impairedFreeVolitionToTheStatutoryDegree : Evidence := .unknown
  deriving Repr

def StateAtConduct.scoped (state : StateAtConduct) (harm : Harm) (source : String) : Guard :=
  if state.incident != harm.key || state.conductAt != harm.conduct.atTime then
    gap source "Beurteilung des Zustands der handelnden Person zum konkreten Schädigungszeitpunkt"
  else .top

def StateAtConduct.unconsciousGround (state : StateAtConduct) (harm : Harm) (asOf : Tick) : Guard :=
  .all [harm.established asOf unconsciousSource,state.scoped harm unconsciousSource,
    fact unconsciousSource "Die Person war bei der konkreten schädigenden Handlung bewusstlos" state.unconscious]

def StateAtConduct.mentalGround (state : StateAtConduct) (harm : Harm) (asOf : Tick) : Guard :=
  .all [harm.established asOf mentalConditionSource,state.scoped harm mentalConditionSource,
    fact mentalConditionSource "Bei der Handlung lag eine krankhafte Störung der Geistestätigkeit vor" state.pathologicalDisturbance,
    fact mentalConditionSource "Der Zustand schloss die freie Willensbestimmung bei dieser Handlung aus"
      state.impairedFreeVolitionToTheStatutoryDegree]

def StateAtConduct.excludingState (state : StateAtConduct) (harm : Harm) (asOf : Tick) : Guard :=
  .any [state.unconsciousGround harm asOf,state.mentalGround harm asOf]

inductive Intoxicant where
  | alcoholicDrink
  | legallySimilarSubstance (designation : String)
  deriving Repr

structure Intoxication where
  incident : IncidentKey
  entry : Occurrence
  intoxicant : Intoxicant
  thisWasATemporaryStateInducedByThatPerson : Evidence := .unknown
  causedTheQualifyingStateAtConduct : Evidence := .unknown
  damageWasUnlawfullyCausedInThatState : Evidence := .unknown
  stateWasEnteredWithoutFault : Evidence := .unknown
  deriving Repr

def Intoxication.applies (intoxication : Intoxication) (state : StateAtConduct) (harm : Harm)
    (asOf : Tick) (source : String) : Guard :=
  if intoxication.incident != harm.key then gap source "Eintritt in den konkret beurteilten Zustand der handelnden Person"
  else .all [state.excludingState harm asOf,
    intoxication.entry.observed asOf "Dokumentierter Eintritt in den vorübergehenden Zustand" [source],
    .check "Der vorübergehende Zustand war spätestens bei der schädigenden Handlung eingetreten"
      (intoxication.entry.atTime ≤ harm.conduct.atTime),
    match intoxication.intoxicant with
    | .alcoholicDrink => .top
    | .legallySimilarSubstance designation => .check "Das gesetzlich gleichgestellte Mittel ist konkret bezeichnet" !designation.isEmpty,
    fact source "Die Person versetzte sich durch das bezeichnete Mittel vorübergehend in den Zustand"
      intoxication.thisWasATemporaryStateInducedByThatPerson,
    fact source "Gerade dieser Zustand wirkte bei der konkreten schädigenden Handlung"
      intoxication.causedTheQualifyingStateAtConduct,
    fact source "Der konkrete Schaden wurde in diesem Zustand widerrechtlich verursacht"
      intoxication.damageWasUnlawfullyCausedInThatState]

def Intoxication.imputedNegligence (intoxication : Intoxication) (state : StateAtConduct) (harm : Harm)
    (asOf : Tick) : Guard :=
  .all [intoxication.applies state harm asOf intoxicationSource,
    .deny (fact intoxicationSource "Die Person ist ohne Verschulden in den Zustand geraten" intoxication.stateWasEnteredWithoutFault)]

def Intoxication.noFaultException (intoxication : Intoxication) (state : StateAtConduct) (harm : Harm)
    (asOf : Tick) : Guard :=
  .all [intoxication.applies state harm asOf noFaultIntoxicationSource,
    fact noFaultIntoxicationSource "Die Person ist ohne Verschulden in den Zustand geraten" intoxication.stateWasEnteredWithoutFault]

inductive SubstanceRecord where
  | established (entry : Intoxication)
  | disproved (knownAbsent : Evidence)
  | unknown | disputed
  deriving Repr

def SubstanceRecord.negligence (record : SubstanceRecord) (state : StateAtConduct) (harm : Harm) (asOf : Tick) : Guard :=
  match record with
  | .established entry => entry.imputedNegligence state harm asOf
  | .disproved known =>
    if known == .no then gap intoxicationSource "Erfassung eines möglichen vorwerfbaren Herbeiführens des Zustands"
    else .deny (fact intoxicationSource "Ein einschlägiger vorübergehender Rauschzustand ist ausdrücklich ausgeschlossen" known)
  | .unknown => gap intoxicationSource "Tatsächlicher und gegebenenfalls vorwerfbarer Eintritt in den vorübergehenden Zustand"
  | .disputed => fact intoxicationSource "Rauschbedingte Herbeiführung des Zustands ist streitig" .disputed

inductive TrafficKind where
  | motorVehicle | railway | suspensionRailway | other
  deriving BEq, Repr

structure TrafficAccident where
  incident : IncidentKey
  began : Occurrence
  kind : TrafficKind
  legallyQualifiesForThisDamage : Evidence := .unknown
  causingTheInjuryWasIntentional : Evidence := .unknown
  deriving Repr

inductive TrafficContext where
  | accident (record : TrafficAccident)
  | establishedOtherwise (proved : Evidence)
  | unknown | disputed
  deriving Repr

structure MinorAssessment where
  incident : IncidentKey
  conductAt : Tick
  completedYearsOfAge : Datum Nat
  traffic : TrafficContext
  requiredInsightAtConduct : Evidence := .unknown
  deriving Repr

def MinorAssessment.ageApplies (age : MinorAssessment) (harm : Harm) (source : String)
    (label : String) (within : Nat → Bool) : Guard :=
  if age.incident != harm.key || age.conductAt != harm.conduct.atTime then
    gap source "Rechtlich vollendetes Lebensalter der verursachenden Person zur Zeit der schädigenden Handlung"
  else match age.completedYearsOfAge with
    | .found years => .check (label ++ s!" bei {years} vollendeten Lebensjahren") (within years)
    | .unknown => gap source "Rechtlich vollendetes Lebensalter ist nicht ermittelt"
    | .disputed => fact source "Vollendetes Lebensalter bei der konkreten Handlung ist streitig" .disputed

def MinorAssessment.youngerThanSeven (age : MinorAssessment) (harm : Harm) (asOf : Tick) : Guard :=
  .all [harm.established asOf underSevenSource,
    age.ageApplies harm underSevenSource "Das siebente Lebensjahr ist noch nicht vollendet" (· < 7)]

def TrafficContext.youngAccident (traffic : TrafficContext) (harm : Harm) (asOf : Tick) (source : String) : Guard :=
  match traffic with
  | .accident record =>
    if record.incident != harm.key then gap source "Verkehrsunfall gerade für denselben Schädigungsvorgang"
    else .all [record.began.observed asOf "Festgestellter Verkehrsunfall" [source],
      .check "Der erfasste Unfall begann spätestens beim Eintritt des Schadens"
        (record.began.atTime ≤ harm.damage.atTime),
      .check "Beteiligt war ein Kraftfahrzeug, eine Schienenbahn oder eine Schwebebahn" (record.kind != .other),
      fact source "Der konkrete Schaden fällt rechtlich unter den gesetzlich erfassten Unfalltatbestand"
        record.legallyQualifiesForThisDamage]
  | .establishedOtherwise known =>
    if known == .no then gap source "Rechtlich einschlägige Unfallart bei widerlegtem Ausschlussbefund"
    else .deny (fact source "Ein einschlägiger Unfall ist für diesen Schaden ausdrücklich ausgeschlossen" known)
  | .unknown => gap source "Unfall mit einem gesetzlich erfassten Verkehrsmittel und Bezug zum Schaden"
  | .disputed => fact source "Der gesetzlich erfasste Unfalltatbestand ist streitig" .disputed

def MinorAssessment.trafficAge (age : MinorAssessment) (harm : Harm) (asOf : Tick) (source : String) : Guard :=
  .all [harm.established asOf source,
    age.ageApplies harm source "Das siebente und noch nicht das zehnte Lebensjahr ist vollendet" (fun years => 7 ≤ years && years < 10),
    age.traffic.youngAccident harm asOf source]

def MinorAssessment.deliberateTrafficInjury (age : MinorAssessment) (harm : Harm) (asOf : Tick) : Guard :=
  .all [age.trafficAge harm asOf deliberateInjurySource,
    match age.traffic with
    | .accident record => fact deliberateInjurySource "Das Kind hat die konkrete Verletzung vorsätzlich herbeigeführt"
        record.causingTheInjuryWasIntentional
    | _ => gap deliberateInjurySource "Vorsatz hinsichtlich der konkreten Verletzung aus dem geprüften Unfall"]

def MinorAssessment.trafficProtection (age : MinorAssessment) (harm : Harm) (asOf : Tick) : Guard :=
  .all [age.trafficAge harm asOf youngTrafficSource,.deny (age.deliberateTrafficInjury harm asOf)]

def MinorAssessment.minorWithoutInsight (age : MinorAssessment) (harm : Harm) (asOf : Tick) : Guard :=
  .all [harm.established asOf noInsightSource,
    age.ageApplies harm noInsightSource "Das achtzehnte Lebensjahr ist noch nicht vollendet" (· < 18),
    .deny (fact noInsightSource "Die Person hatte bei der konkreten Handlung die zur Erkenntnis der Verantwortlichkeit erforderliche Einsicht"
      age.requiredInsightAtConduct)]

def MinorAssessment.lacksInsight (age : MinorAssessment) (harm : Harm) (asOf : Tick) : Guard :=
  .all [age.minorWithoutInsight harm asOf,
    .deny (.any [age.youngerThanSeven harm asOf,age.trafficProtection harm asOf])]

def MinorAssessment.excludes (age : MinorAssessment) (harm : Harm) (asOf : Tick) : Guard :=
  .any [age.youngerThanSeven harm asOf,age.trafficProtection harm asOf,age.minorWithoutInsight harm asOf]

structure Accountability where
  state : StateAtConduct
  substance : SubstanceRecord
  minor : MinorAssessment
  deriving Repr

def Accountability.attributeNegligence (record : Accountability) (harm : Harm) (asOf : Tick) : Guard :=
  record.substance.negligence record.state harm asOf

def Accountability.excludes (record : Accountability) (harm : Harm) (asOf : Tick) : Guard :=
  .any [record.minor.excludes harm asOf,record.state.excludingState harm asOf]

def Accountability.imputationFor (record : Accountability) (ground : TortGround) (asOf : Tick) : Guard :=
  .all [record.attributeNegligence ground.harm asOf,ground.withAttributedNegligence asOf]

def Accountability.excludesFor (record : Accountability) (ground : TortGround) (asOf : Tick) : Guard :=
  let harm := ground.harm
  .any [record.minor.excludes harm asOf,
    .all [record.state.excludingState harm asOf,.deny (record.imputationFor ground asOf)]]

def Accountability.ordinaryCompensation (record : Accountability) (ground : TortGround) (asOf : Tick) : Guard :=
  let harm := ground.harm
  .any [.all [.deny (record.excludes harm asOf),ground.established asOf],
    .all [.deny (record.minor.excludes harm asOf),record.imputationFor ground asOf]]

end GermanLegalLean.BGB.TortAccountability
