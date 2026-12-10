import GermanLegalLean.Statutes.BGB.ContinuedCommunityDescendantExclusion
import GermanLegalLean.Statutes.BGB.ContinuedCommunityTakeover

namespace GermanLegalLean.BGB.ContinuedCommunityTestamentaryTakeover

open FamilySupport ContinuedCommunityDescendantExclusion ContinuedCommunityTestamentaryConsent
open ContinuedCommunitySuccession (ContinuedInterest)
open ContinuedCommunityOffsets (sameContinuation)
open ContinuedCommunityDistribution (Distribution)
open ContinuedCommunityTakeover (TakenObject TakeoverContext TakeoverExercise SurvivorSurvivalRecord)

abbrev rightsSource := "bgb.1515.1.1.testamentary-takeover-right-of-a-descendant-on-partition-against-value"
abbrev farmSource := "bgb.1515.2.1.farm-may-be-valued-at-earnings-value-or-a-price-not-below-it"
abbrev correspondingSource := "bgb.1515.2.2.corresponding-farm-valuation-under-section-2049"
abbrev survivorSource := "bgb.1515.3.1.survivor-may-be-granted-the-specific-farm-takeover-right"

inductive Recipient where
  | descendant (interest : ContinuedInterest)
  | survivingSpouse (person : String) (history : SurvivorSurvivalRecord)
  deriving Repr

def Recipient.person : Recipient → String
  | .descendant interest => interest.person
  | .survivingSpouse survivor _ => survivor

def takeoverSubject (item beneficiary : String) : String :=
  toString item.length ++ ":" ++ item ++ beneficiary

structure FarmAppraisal where
  pool : String
  asset : String
  valueAt : Tick
  sustainablyObtainableNetIncome : Option Int
  legallyQualifiedOperationAndPriorUse : Evidence := .unknown
  earningsValueCents : Option Nat
  conversionOfThatNetIncomeToEarningsValueVerified : Evidence := .unknown
  deriving Repr

def FarmAppraisal.checked (r : FarmAppraisal) (pool asset : String) (atTime : Tick) : Guard :=
  if r.pool != pool || r.asset != asset || r.valueAt != atTime then
    gap correspondingSource "Bewertung, nachhaltig erzielbarer Reinertrag und maßgeblicher Zeitpunkt gehören zu genau diesem Landgut dieser Masse"
  else .all [
    (match r.sustainablyObtainableNetIncome with
     | some value => fact correspondingSource s!"Der Reinertrag von {value} Cent ist bei ordnungsmäßiger Bewirtschaftung und bisheriger wirtschaftlicher Bestimmung nachhaltig erzielbar"
         r.legallyQualifiedOperationAndPriorUse
     | none => gap correspondingSource "Der nachhaltig erzielbare Reinertrag des Landguts bei ordnungsmäßiger Bewirtschaftung ist ermittelt"),
    (match r.earningsValueCents with
     | some _ => fact correspondingSource "Der ermittelte Ertragswert beruht auf genau diesem einschlägig geprüften Reinertrag"
         r.conversionOfThatNetIncomeToEarningsValueVerified
     | none => gap correspondingSource "Der nach den gesetzlichen Ertragsgrundlagen bemessene Ertragswert ist festgestellt")]

inductive FarmTerm where
  | expresslyAtEarningsValue
  | expresslyAtSetPrice (amountCents : Nat)
  | genuineDoubtAfterInterpretingTheWill
  | interpretationUnknown | interpretationDisputed
  deriving Repr

structure FarmTakeover where
  clause : ClauseKey
  asset : String
  term : FarmTerm
  appraisal : FarmAppraisal
  legallyQualifiesAsLandgut : Evidence := .unknown
  appraisalAtTheLegallyRelevantTime : Evidence := .unknown
  termLegallyAttributedToThisVeryTakeoverAndClause : Evidence := .unknown
  deriving Repr

def FarmTakeover.bound (f : FarmTakeover) (o : TakenObject) (clause : ClauseKey) : Guard :=
  if f.clause != clause then gap farmSource "Die besondere Bewertungsanordnung ist der genau maßgeblichen letztwilligen Klausel zugeordnet"
  else match o with
  | .item n _ _ =>
    if n != f.asset then gap farmSource "Die spezielle Landgutanordnung und der genau bezeichnete zu übernehmende Gegenstand gehören zusammen"
    else .all [.check "Das besondere Übernahmerecht bezeichnet dieses einzelne Landgut" !n.isEmpty,
      fact farmSource "Das konkret zu übernehmende Gut erfüllt die rechtlichen Voraussetzungen eines Landguts"
        f.legallyQualifiesAsLandgut,
      fact farmSource "Die für das Landgut rechtlich maßgebliche Anordnung gehört zum genau geprüften Übernahmerecht"
        f.termLegallyAttributedToThisVeryTakeoverAndClause]
  | .wholePool .. => .bottom

def FarmTakeover.appraised (f : FarmTakeover) (pool : String) (atTime : Tick) : Guard := .all [
  f.appraisal.checked pool f.asset atTime,
  fact correspondingSource "Der Bewertungszeitpunkt ist für den konkret maßgeblichen Übernahmevorgang rechtlich zutreffend"
    f.appraisalAtTheLegallyRelevantTime]

def FarmTakeover.specialPricing (f : FarmTakeover) (pool : String) (atTime : Tick) : Guard :=
  match f.term with
  | .expresslyAtEarningsValue | .genuineDoubtAfterInterpretingTheWill => .top
  | .expresslyAtSetPrice requested => .all [f.appraised pool atTime,
    match f.appraisal.earningsValueCents with
    | some floor => .check "Der ausdrücklich bestimmte Übernahmepreis erreicht mindestens den Ertragswert" (floor ≤ requested)
    | none => gap farmSource "Der zur Überprüfung der Mindesthöhe maßgebliche Ertragswert ist bestimmt"]
  | .interpretationUnknown => gap farmSource "Auslegungsbefund zum konkret gemeinten Landgutpreis und gegebenenfalls ein verbleibender Zweifel sind festgestellt"
  | .interpretationDisputed => fact correspondingSource "Auslegung des konkreten testamentarischen Landgutpreises ist streitig" .disputed

def FarmTakeover.price (f : FarmTakeover) (pool : String) (atTime : Tick) : Option Nat :=
  if !(f.appraised pool atTime).established || !(f.specialPricing pool atTime).established then none else
    match f.term with
    | .expresslyAtEarningsValue | .genuineDoubtAfterInterpretingTheWill => f.appraisal.earningsValueCents
    | .expresslyAtSetPrice amount => some amount
    | _ => none

structure OrdinaryValue where
  pool : String
  asset : String
  takenValueAt : Tick
  compensationCents : Nat
  applicableLegalValueMeasured : Evidence := .unknown
  deriving Repr

inductive TakeoverTerm where
  | ordinary (value : Option OrdinaryValue)
  | farm (conditions : FarmTakeover)
  | unknown | disputed
  deriving Repr

structure Order where
  matter : TestamentaryMatter
  distribution : Distribution
  designated : Recipient
  object : TakenObject
  term : TakeoverTerm
  personNamedInThisTakeoverClause : String
  rightRefersToThisSpecificObjectInThisPartition : Evidence := .unknown
  clauseAllowsOrdinaryDescendantsTakeoverAgainstValueIfSpecialAmountFails : Evidence := .unknown
  ordinaryFallbackValue : Option OrdinaryValue := none
  examinedBeforeSurvivorsDeathWithinSameTick : Evidence := .unknown

def Order.scope (r : Order) (source : String) : Guard :=
  let c := r.matter.continuation
  let wanted := match r.designated with
    | .descendant _ => WillKind.takeoverByDescendant
    | .survivingSpouse .. => WillKind.takeoverLandBySurvivor
  if !sameContinuation c r.distribution.phase.original then
    gap source "Das Übernahmerecht ist genau dieser fortgesetzten Gütergemeinschaft und ihrer Auseinandersetzung zugeordnet"
  else .all [r.matter.clauseEffective source,
    .check "Art und Bezeichnung der konkreten letztwilligen Anordnung passen zum Übernahmegegenstand"
      (r.matter.clause.kind == wanted && r.matter.clause.subject == takeoverSubject r.object.id r.designated.person &&
        r.personNamedInThisTakeoverClause == r.designated.person && !r.personNamedInThisTakeoverClause.isEmpty),
    fact source "Die konkret geprüfte Verfügung räumt gerade diesem Beteiligten ein Übernahmerecht am bezeichneten Gegenstand bei dieser Teilung ein"
      r.rightRefersToThisSpecificObjectInThisPartition]

def Order.asTakeoverContext (r : Order) : TakeoverContext := ⟨r.distribution,r.object,⟨0,.unknown⟩,.unknown⟩

def Order.recipientQualifiedAt (r : Order) (atTime : Tick) (source : String)
    (precedesDeathAtSameMark : Evidence := .unknown) : Guard :=
  match r.designated with
  | .descendant interest => interest.qualified r.matter.continuation atTime source
  | .survivingSpouse survivor history => .all [
    .check "Die konkret begünstigte Person ist dieselbe ursprüngliche überlebende Eheperson" (survivor == r.matter.death.survivor),
    if history.subsequentDeathByExamination.occurred == .yes && history.subsequentDeathByExamination.time == some atTime then
      .all [fact source "Der ursprüngliche Überlebende lebte beim konkret bezeichneten Vorgang" history.aliveWhenProposed,
        fact source "Der geprüfte Vorgang ging dem späteren Tod des Überlebenden innerhalb derselben Marke voran" precedesDeathAtSameMark]
    else history.alive {r.asTakeoverContext with distribution.point.atTime := atTime}]

def Order.termsApplyAt (r : Order) (atTime : Tick) : Guard :=
  let regular := fact rightsSource "Das selbstständig wirksame Übernahmerecht des Abkömmlings sieht den gesetzlichen Wertersatz auch bei unwirksamer Sonderbewertung vor"
    r.clauseAllowsOrdinaryDescendantsTakeoverAgainstValueIfSpecialAmountFails
  match r.designated,r.term with
  | .descendant _, .ordinary _ => .top
  | .descendant _, .farm f => .any [regular,.all [f.bound r.object r.matter.clause.key,f.specialPricing r.distribution.subject atTime]]
  | .survivingSpouse .., .farm f => .all [f.bound r.object r.matter.clause.key,f.specialPricing r.distribution.subject atTime]
  | .survivingSpouse .., .ordinary _ => .bottom
  | _, .unknown => gap farmSource "Allgemeines Übernahmerecht eines Abkömmlings oder spezielle Landgutanordnung ist geprüft"
  | _, .disputed => fact farmSource "Der konkrete Inhalt der Übernahmeanordnung ist streitig" .disputed

def Order.right (r : Order) : Guard :=
  let source := match r.designated with
    | .descendant _ => rightsSource
    | .survivingSpouse .. => survivorSource
  let atTime := r.distribution.point.atTime
  .all [r.scope source,r.distribution.pending source,r.object.belongs r.distribution source,
    r.recipientQualifiedAt atTime source r.examinedBeforeSurvivorsDeathWithinSameTick,r.termsApplyAt atTime]

def Order.farmCase (r : Order) : Guard := .all [r.right,
  match r.term with
  | .farm f => .all [f.bound r.object r.matter.clause.key,f.specialPricing r.distribution.subject r.distribution.point.atTime]
  | .ordinary _ => .bottom
  | .unknown => gap farmSource "Die Landgutanordnung und ihre Preisbestimmung sind geklärt"
  | .disputed => fact farmSource "Die Landgutanordnung ist streitig" .disputed]

private def OrdinaryValue.valuation (v : OrdinaryValue) (r : Order) (atTime : Tick) : Option Nat :=
  if v.pool == r.distribution.subject && v.asset == r.object.id && v.takenValueAt == atTime &&
      v.applicableLegalValueMeasured == .yes then some v.compensationCents else none

def Order.valuationAt (r : Order) (atTime : Tick) : Option Nat :=
  match r.term with
  | .ordinary v => v.bind (·.valuation r atTime)
  | .farm f =>
    let special := Guard.all [f.bound r.object r.matter.clause.key,f.specialPricing r.distribution.subject atTime]
    if special.established then f.price r.distribution.subject atTime
    else if special.established false && r.clauseAllowsOrdinaryDescendantsTakeoverAgainstValueIfSpecialAmountFails == .yes then
      match r.designated with
      | .descendant _ => r.ordinaryFallbackValue.bind (·.valuation r atTime)
      | .survivingSpouse .. => none
    else none
  | _ => none

structure Exercise where
  clause : ClauseKey
  event : TakeoverExercise
  interestWhenExercised : Recipient
  deriving Repr

def Exercise.incursReplacement (e : Exercise) (r : Order) : Guard :=
  let atThisOrder := match r.designated,e.interestWhenExercised with
    | .descendant first,.descendant thenHeld =>
      first.person == thenHeld.person && first.share == thenHeld.share && first.pool == thenHeld.pool
    | .survivingSpouse first _,.survivingSpouse thenAlive _ => first == thenAlive
    | _,_ => false
  let onlyApplicant := {r with designated := e.interestWhenExercised}
  if e.clause != r.matter.clause.key || !atThisOrder then
    gap rightsSource "Tatsächliche Ausübung und Person gehören zu dieser Klausel und dem konkret eingeräumten Übernahmerecht"
  else .all [r.scope rightsSource,e.event.forParty r.asTakeoverContext r.designated.person rightsSource,
    match e.event.exercisedAt.time with
    | some whenActed => .all [onlyApplicant.recipientQualifiedAt whenActed rightsSource e.event.survivorActedBeforeTheLaterDeathWithinSameTick,
      r.termsApplyAt whenActed]
    | none => gap rightsSource "Ausübungszeitpunkt und Rechtsstellung des Übernehmenden sind konkret festgestellt"]

def Exercise.amount (e : Exercise) (r : Order) : Option Nat := do
  if !((e.incursReplacement r).established) then none else
    let date ← e.event.exercisedAt.time
    r.valuationAt date

def Order.rules (r : Order) (exercise : Option Exercise := none) : List (Branch String) :=
  let loc := r.distribution.point.atTime
  let subject := r.object.id ++ " / " ++ r.designated.person
  let applicableSource := match r.designated with
    | .descendant _ => rightsSource
    | .survivingSpouse .. => survivorSource
  let payable := exercise.bind (·.amount r)
  let right := r.right
  let caseFarm := r.farmCase
  [emit "ausuebungsbefugnis-bei-teilungszeitpunkt" subject
     "Dem konkret bezeichneten Beteiligten steht bei der Teilung das testamentarisch eingeräumte Übernahmerecht gegen Wertersatz zu."
     [applicableSource,requiredSource] right (some loc),
   emit "ertragswert-oder-hoeherer-zulaessiger-uebernahmepreis" subject
     ((if caseFarm.established then r.valuationAt loc else none).elim
       "Der im konkreten Fall zulässige Wertansatz folgt aus Ertragswert oder einer den Ertragswert erreichenden Preisbestimmung."
       (fun amount => s!"Der Preis nach dem konkret beurteilten Ertragswertmaßstab beträgt {amount} Cent."))
     [applicableSource,farmSource,correspondingSource] caseFarm (some loc),
   emit "nach-auslegung-verbleibender-zweifel-ertragswert" subject
     "Nach der abgeschlossenen Auslegung bleibt für die gesetzlich gebundene Landgutübernahme ein relevanter Zweifel über den Preis. Es gilt der Ertragswert."
     [correspondingSource] (.all [caseFarm,match r.term with
       | .farm f => match f.term with
         | .genuineDoubtAfterInterpretingTheWill => .top
         | .interpretationUnknown => gap correspondingSource "Ein echter nach Auslegung verbleibender Zweifel ist ermittelt"
         | .interpretationDisputed => fact correspondingSource "Auslegung über den gewählten Wertmaßstab ist streitig" .disputed
         | _ => .bottom
       | _ => .bottom]) (some loc),
   emit "wertersatzpflicht-aus-wirksam-ausgeuebtem-testamentarischem-uebernahmerecht" subject
     (payable.elim "Die wirksame Ausübung trägt den Wertersatz dem Grunde nach. Die Bezifferung hängt vom konkret belegten Wertansatz ab."
       (fun amount => s!"Bei der wirksamen Ausübung ist eine Wertersatzpflicht in Höhe von {amount} Cent entstanden."))
     [applicableSource,farmSource] (exercise.elim (gap rightsSource "Die tatsächliche rechtlich wirksame Ausübung ist für diesen Gegenstand und Beteiligten belegt")
       (·.incursReplacement r)) (exercise.bind (·.event.exercisedAt.time))]

end GermanLegalLean.BGB.ContinuedCommunityTestamentaryTakeover
