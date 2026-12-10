import GermanLegalLean.Statutes.HGB.BrokerDiary

namespace GermanLegalLean.HGB.BrokerDiaryPenalty

open BGB.AvoidanceGrounds (Moment Observation)

abbrev omissionSource := "hgb.103.1.1.omission-of-diary-intentional-or-negligent"
abbrev irregularSource := "hgb.103.1.1.keeping-diary-contrary-to-section-100-paragraph-1"
abbrev destructionSource := "hgb.103.1.2.intentional-early-destruction-of-diary"
abbrev fineSource := "hgb.103.2.1.discretionary-fine-up-to-five-thousand-euros"

inductive Fault where
  | intentional | negligent | neither | unresolved
  deriving Repr

def Fault.intent (f : Fault) : Guard :=
  match f with
  | .intentional => .top
  | .negligent | .neither => .bottom
  | .unresolved => .fact "Vorsatz zum maßgeblichen Verhalten ist ungeklärt" .unknown [destructionSource]

def Fault.intentOrNegligence (f : Fault) : Guard :=
  match f with
  | .intentional | .negligent => .top
  | .neither => .bottom
  | .unresolved => .fact "Vorsatz oder Fahrlässigkeit zum maßgeblichen Verhalten ist ungeklärt" .unknown [omissionSource,irregularSource]

structure Destruction where
  occurred : Observation
  brokerDestroyedDiary : Evidence
  lawfulSubstituteRetained : Evidence
  deriving Repr

inductive Conduct where
  | omit | keepIrregularly | destroy (event : Destruction)
  deriving Repr

structure Review where
  diary : BrokerDiary.Review
  asOf : Moment
  conduct : Conduct
  fault : Fault
  unlawfulAndReproachable : Evidence
  penaltyVersionApplies : Evidence
  deriving Repr

def Review.scope (r : Review) : Guard := .all [
  r.diary.mustKeepDiary,
  .fact "Der für die Ahndung geprüfte Normenstand ist nach Tatzeit und späteren Änderungen anwendbar"
    r.penaltyVersionApplies [omissionSource,irregularSource,destructionSource,fineSource],
  .check "Der festgestellte Tagebuchstand liegt spätestens am Prüfzeitpunkt"
    (r.diary.status.assessment.asOf.noLaterThan r.asOf),
  .fact "Das zu prüfende Verhalten ist rechtswidrig und der handelnden Person vorwerfbar"
    r.unlawfulAndReproachable [omissionSource,irregularSource,destructionSource]]

def Review.omission (r : Review) : Guard :=
  match r.conduct with
  | .omit => .all [r.scope, r.diary.omitsRequiredDiary, r.fault.intentOrNegligence]
  | _ => .bottom

def Review.irregularKeeping (r : Review) : Guard :=
  match r.conduct with
  | .keepIrregularly => .all [r.scope, r.diary.defectiveDiary, r.fault.intentOrNegligence]
  | _ => .bottom

def Review.earlyDestruction (r : Review) : Guard :=
  match r.conduct with
  | .destroy event => .all [
    r.scope, r.fault.intent,
    .fact "Das betroffene Tagebuch wurde vor dieser Vernichtung geführt" r.diary.diaryKept [destructionSource],
    event.occurred.seen r.asOf "Die Vernichtung ist bis zum Prüfzeitpunkt erfolgt" [destructionSource],
    .fact "Der Makler hat dieses konkrete Tagebuch vernichtet" event.brokerDestroyedDiary [destructionSource],
    .deny (.fact "Die Tagebuchdaten werden zulässigerweise vollständig als Ersatz aufbewahrt"
      event.lawfulSubstituteRetained [destructionSource]),
    match event.occurred.when? with
    | some destroyed => r.diary.mustPreserveAt destroyed
    | none => .fact "Der Vernichtungszeitpunkt ist ungeklärt" .unknown [destructionSource]]
  | _ => .bottom

def Review.offence (r : Review) : Guard := .any [r.omission,r.irregularKeeping,r.earlyDestruction]

def Fault.ordinaryMaximum : Fault → Option Nat
  | .intentional => some 5000
  | .negligent => some 2500
  | .neither | .unresolved => none

def Review.withinOrdinaryFineRange (r : Review) (euros : Nat) : Guard := .all [
  r.offence,
  .check "Der geprüfte Betrag erreicht das gesetzliche Mindestmaß von fünf Euro" (5 ≤ euros),
  match r.fault.ordinaryMaximum with
  | some maximum => .check "Der Betrag überschreitet das für den Schuldgrad geltende Regelhöchstmaß nicht" (euros ≤ maximum)
  | none => .fact "Das schuldgradabhängige Regelhöchstmaß ist ungeklärt" .unknown [fineSource]]

def Review.gainAllowsExceedingMaximum (r : Review) (attributableGainEuros : Option Nat) : Guard := .all [
  r.offence,
  match r.fault.ordinaryMaximum, attributableGainEuros with
  | some maximum, some gain => .check "Das Regelhöchstmaß reicht nicht aus, um den aus der Tat gezogenen wirtschaftlichen Vorteil zu übersteigen"
      (maximum ≤ gain)
  | _, _ => .fact "Festgestellter wirtschaftlicher Vorteil oder Regelhöchstmaß ist ungeklärt" .unknown [fineSource]]

end GermanLegalLean.HGB.BrokerDiaryPenalty
