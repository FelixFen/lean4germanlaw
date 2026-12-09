import GermanLegalLean.Core

namespace GermanLegalLean
namespace BGB

def observedTime (label : String) (time asOf : Tick) : Guard :=
  Guard.check (label ++ " spätestens zum Bezugspunkt") (time ≤ asOf)

structure PersonFacts where
  completedAge : Option Nat := none
  pathologicalDisorder : Evidence := .unknown
  freeChoiceExcluded : Evidence := .unknown
  transientByNature : Evidence := .unknown
  unconscious : Evidence := .unknown
  temporaryDisturbance : Evidence := .unknown
  deriving Repr

namespace PersonFacts

def ageTest (facts : PersonFacts) (time : Tick) (question : String)
    (test : Nat → Bool) : Guard :=
  let label := s!"Vollendetes Lebensalter bei t={time}: {question}"
  let sources := ["bgb.2.1.adult", "bgb.104.1.under-seven", "bgb.106.1.limited",
    "bgb.187.2.2.age"]
  match facts.completedAge with
  | none => .fact label .unknown sources
  | some age => .fact (label ++ s!" (Eingabe: {age})") (if test age then .yes else .no) sources

def adult (facts : PersonFacts) (t : Tick) :=
  facts.ageTest t "mindestens achtzehn Jahre" (18 ≤ ·)

def underSeven (facts : PersonFacts) (t : Tick) :=
  facts.ageTest t "unter sieben Jahren" (· < 7)

def lastingIncapacity (facts : PersonFacts) (t : Tick) : Guard :=
  let sources := ["bgb.104.2.persistent-disorder"]
  .all [
    .fact s!"Krankhafte Störung der Geistestätigkeit bei t={t}" facts.pathologicalDisorder sources,
    .fact s!"Ausschluss freier Willensbestimmung bei t={t}" facts.freeChoiceExcluded sources,
    .deny (.fact s!"Zustand seiner Natur nach vorübergehend bei t={t}" facts.transientByNature sources)]

def incapable (facts : PersonFacts) (t : Tick) : Guard :=
  .any [facts.underSeven t, facts.lastingIncapacity t]

def limited (facts : PersonFacts) (t : Tick) : Guard :=
  .all [.deny (facts.adult t), .deny (facts.incapable t)]

def temporary (facts : PersonFacts) (t : Tick) : Guard :=
  .fact s!"Einschlägige vorübergehende Störung bei Abgabe t={t}" facts.temporaryDisturbance
    ["bgb.105.2.1.temporary-disorder"]

def unconsciousAt (facts : PersonFacts) (t : Tick) : Guard :=
  .fact s!"Bewusstlosigkeit bei Abgabe t={t}" facts.unconscious ["bgb.105.2.1.unconscious"]

def nullDeclaration (facts : PersonFacts) (t : Tick) : Guard :=
  .any [facts.incapable t, facts.unconsciousAt t, facts.temporary t]

def rules (facts : PersonFacts) (s : Situation) (declared : Guard) : List Rule :=
  let t := s.declarationAt
  let person := Subject.person s.actor
  let declaration := Subject.declaration s.declaration
  let adult := facts.adult t
  let underSeven := facts.underSeven t
  let lasting := facts.lastingIncapacity t
  let incapable := facts.incapable t
  let limited := facts.limited t
  let ageSource := "bgb.2.1.adult"
  let ageIncapacity := "bgb.104.1.under-seven"
  let lastingIncapacity := "bgb.104.2.persistent-disorder"
  let incapacitySources := [ageIncapacity, lastingIncapacity]
  [
    mkRule "adult" [ageSource] person .adult adult t,
    mkRule "minor" [ageSource] person .minor (.deny adult) t,
    mkRule "incapacity-age" [ageIncapacity] person .incapable underSeven t,
    mkRule "incapacity-lasting" [lastingIncapacity] person .incapable lasting t,
    mkRule "capacity-limited" ("bgb.106.1.limited" :: ageSource :: incapacitySources)
      person .limited limited t,
    mkRule "capacity-adult" (ageSource :: incapacitySources) person .fullCapacity
      (.all [adult, .deny incapable]) t,
    mkRule "declaration-void-incapacity" ("bgb.105.1.1.incapacity" :: incapacitySources)
      declaration .declarationVoid (.all [declared, incapable]) t,
    mkRule "declaration-void-unconscious" ["bgb.105.2.1.unconscious"]
      declaration .declarationVoid (.all [declared, facts.unconsciousAt t]) t,
    mkRule "declaration-void-transient" ["bgb.105.2.1.temporary-disorder"]
      declaration .declarationVoid (.all [declared, facts.temporary t]) t
  ]

end PersonFacts

/-- Abgabe und rechtlich maßgeblicher Zugang beziehungsweise Ereigniszeit.
    Zugangsprüfung wird als externe Fallfeststellung entgegengenommen. -/
structure Stamp where
  madeAt : Tick
  time : Tick
  occurred : Evidence := .unknown
  access : Evidence := .unknown
  deriving Repr

def Stamp.known (time : Tick) : Stamp := ⟨time, time, .yes, .yes⟩

def Stamp.guard (stamp : Stamp) (label : String) (asOf : Tick) : Guard :=
  .all [
    observedTime label stamp.time asOf,
    .check (label ++ ": Abgabe vor oder bei Zugang") (stamp.madeAt ≤ stamp.time),
    .fact (label ++ s!": Ereignis, Abgabe t={stamp.madeAt}") stamp.occurred,
    .fact (label ++ s!": erforderlicher wirksamer Zugang bei t={stamp.time}") stamp.access
      ["bgb.130.1.1.absence-and-receipt", "bgb.131.1.1.recipient-incapacity",
        "bgb.131.2.1.recipient-limited", "bgb.131.2.2.recipient-exception"]]

inductive Role where
  | actor | counterparty | representative | other
  deriving BEq, DecidableEq, Repr

/-- Aus der externen Zuordnung folgt die Befugnis in der angegebenen Rolle. -/
structure Communication where
  id : String
  stamp : Stamp
  fromRole : Role
  toRole : Role
  actorAuthorized : Evidence := .unknown
  deriving Repr

def Communication.guard (message : Communication) (label : String) (asOf : Tick) : Guard :=
  .all [
    message.stamp.guard (label ++ " " ++ message.id) asOf,
    .fact (label ++ s!" {message.id}: Befugnis des Erklärenden in der angegebenen Rolle")
      message.actorAuthorized ["bgb.1629.1.1.parental-representation",
        "bgb.1789.2.1.guardian-representation"]]

/-- Ein ausgewähltes Leistungsereignis mit rechtlich beurteiltem Bewirken. -/
structure Performance where
  id : String
  time : Tick
  effected : Evidence := .unknown
  deriving Repr

def Performance.guard (p : Performance) (label : String) (cutoff : Tick)
    (sources : List String) : Guard :=
  .all [
    observedTime label p.time cutoff,
    .fact (label ++ s!" {p.id} bei t={p.time} bewirkt") p.effected sources]

structure DailyFacts where
  dailyTransaction : Evidence := .unknown
  lowValueMeans : Evidence := .unknown
  performance : Option Performance := none
  performanceClosed : Evidence := .unknown
  counterperformanceAgreed : Evidence := .unknown
  counterperformance : Option Performance := none
  counterperformanceClosed : Evidence := .unknown
  dangerPerson : Evidence := .unknown
  dangerAssets : Evidence := .unknown
  deriving Repr

def DailyFacts.none : DailyFacts := {
  dailyTransaction := .no, performanceClosed := .yes, counterperformanceClosed := .yes }

def absentEvidence : Evidence → Evidence
  | .yes => .no
  | .disputed => .disputed
  | _ => .unknown

/-- The non-occurrence test never licenses a negative conclusion from an open list. -/
def recordedPerformance (record : Option Performance) (closed : Evidence) (label : String)
    (cutoff : Tick) (sources : List String) : Guard :=
  match record with
  | some performance => performance.guard label cutoff sources
  | none => .fact (label ++ ": Bewirken") (absentEvidence closed) sources

def DailyFacts.rules (f : DailyFacts) (s : Situation) (atConclusion : PersonFacts)
    (contract : Guard) : List Rule :=
  let scope := "bgb.105a.1.daily-low-means"
  let fiction := "bgb.105a.1.performance-fiction"
  let exception := "bgb.105a.2.serious-danger"
  let performance := recordedPerformance f.performance f.performanceClosed "Leistung § 105a"
    s.asOf [fiction]
  let counterperformance := recordedPerformance f.counterperformance f.counterperformanceClosed
    "Gegenleistung § 105a" s.asOf [fiction]
  let agreed := Guard.fact "Gegenleistung § 105a vereinbart" f.counterperformanceAgreed [fiction]
  let danger := Guard.any [
    .fact "Erhebliche Gefahr für die Person § 105a" f.dangerPerson [exception],
    .fact "Erhebliche Gefahr für das Vermögen § 105a" f.dangerAssets [exception]]
  let base := Guard.all [
    contract, atConclusion.adult s.actAt, atConclusion.incapable s.actAt,
    .fact "Geschäft des täglichen Lebens" f.dailyTransaction [scope],
    .fact "Mit geringwertigen Mitteln bewirkbar" f.lowValueMeans [scope]]
  let subject := Subject.contract s.act
  let activation := f.performance.map fun p => max s.actAt p.time
  let sources := [scope, fiction, exception, "bgb.2.1.adult",
    "bgb.104.1.under-seven", "bgb.104.2.persistent-disorder"]
  [
    mkRule "daily-fiction-single" sources subject .performanceFiction
      (.all [base, performance, .deny agreed, .any [danger, .deny danger]]) activation,
    mkRule "daily-fiction-reciprocal" sources subject .performanceFiction
      (.all [base, performance, agreed, counterperformance, .any [danger, .deny danger]])
      (do
        let first ← activation
        let second ← f.counterperformance
        pure (max first second.time)),
    mkRule "daily-danger-excludes" [scope, exception] subject .fictionExcluded
      (.all [base, danger]) s.actAt
  ]

end BGB
end GermanLegalLean
