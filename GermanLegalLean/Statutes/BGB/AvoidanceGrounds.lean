import GermanLegalLean.Statutes.BGB.Deadlines

namespace GermanLegalLean.BGB.AvoidanceGrounds

open Std.Time

def contentSource := "bgb.119.1.1.content-error"
def actionSource := "bgb.119.1.1.declaration-error"
def counterfactualSource := "bgb.119.1.1.counterfactual"
def propertySource := "bgb.119.2.1.essential-property"
def transmissionSource := "bgb.120.1.wrong-transmission"
def promptSource := "bgb.121.1.1.unverzueglich"
def dispatchSource := "bgb.121.1.2.prompt-dispatch"
def errorLimitSource := "bgb.121.2.1.ten-year-bar"
def damageSource := "bgb.122.1.1.reliance-liability"
def capSource := "bgb.122.1.1.validity-interest-cap"
def knowledgeSource := "bgb.122.2.1.knowledge-exclusion"
def fraudSource := "bgb.123.1.1.fraud"
def threatSource := "bgb.123.1.1.threat"
def thirdFraudSource := "bgb.123.2.1.third-party-fraud"
def directRightSource := "bgb.123.2.2.directly-acquired-right"
def yearSource := "bgb.124.1.1.one-year"
def discoverySource := "bgb.124.2.1.discovery"
def coercionEndSource := "bgb.124.2.1.coercion-ends"
def adjustmentSource := "bgb.124.2.2.suspension-reference"
def fraudThreatLimitSource := "bgb.124.3.1.ten-year-bar"

/-- Lokaler Kalendertag und Sekunde innerhalb des Tages. Die Fristberechnung
    verwendet Kalendertage. Die Sekunde ordnet Ereignisse am selben Tag. -/
structure Moment where
  day : Deadlines.Date
  second : Fin 86400 := 0
  deriving Repr

def Moment.noLaterThan (a b : Moment) : Bool :=
  ((compare a.day b.day).then (compare a.second.val b.second.val)).isLE

def Moment.display (m : Moment) : String :=
  s!"{Deadlines.dateText m.day} (Tagessekunde {m.second.val})"

def Moment.tick? (m : Moment) : Option Tick :=
  let day := m.day.toDaysSinceUNIXEpoch.val
  if day < 0 then none else some (day.toNat * 86400 + m.second.val)

inductive Observation where
  | occurred (time : Moment)
  | absent | unknown | disputed
  deriving Repr

def Observation.when? : Observation → Option Moment
  | .occurred time => some time
  | _ => none

def Observation.seen (event : Observation) (asOf : Moment) (label : String)
    (sources : List String := []) : Guard :=
  match event with
  | .occurred time => .all [
      .fact s!"{label} am {time.display}" .yes sources,
      .check "Ereignis lag bis zum Prüfzeitpunkt vor" (time.noLaterThan asOf)]
  | .absent => .fact (label ++ " bis zum Prüfzeitpunkt") .no sources
  | .unknown => .fact label .unknown sources
  | .disputed => .fact label .disputed sources

private def eventsOrdered (earlier later : Observation) : Guard :=
  match earlier, later with
  | .occurred first, .occurred second =>
    .check "Reihenfolge der bezeichneten Ereignisse" (first.noLaterThan second)
  | _, _ => .top

inductive Ground where
  | contentError | declarationError | essentialProperty | transmission | fraud | threat
  deriving BEq, DecidableEq, Repr

def Ground.errorBased : Ground → Bool
  | .fraud | .threat => false
  | _ => true

def Ground.source : Ground → String
  | .contentError => contentSource
  | .declarationError => actionSource
  | .essentialProperty => propertySource
  | .transmission => transmissionSource
  | .fraud => fraudSource
  | .threat => threatSource

def Ground.label : Ground → String
  | .contentError => "Inhaltsirrtum (§ 119 Abs. 1)"
  | .declarationError => "Erklärungsirrtum (§ 119 Abs. 1)"
  | .essentialProperty => "Irrtum über verkehrswesentliche Eigenschaften (§ 119 Abs. 2)"
  | .transmission => "unrichtige Übermittlung (§ 120)"
  | .fraud => "arglistige Täuschung (§ 123 Abs. 1)"
  | .threat => "widerrechtliche Drohung (§ 123 Abs. 1)"

inductive Audience where
  | specified (person : String)
  | notRequired | unknown | disputed
  deriving Repr

inductive PropertyBearer where
  | person | thing | other | unknown | disputed
  deriving Repr

inductive Carrier where
  | messenger | transmissionDevice | outside | unknown | disputed
  deriving Repr

structure Counterfactual where
  wouldRefrainWithKnowledge : Evidence := .unknown
  decisionReasonableOnFacts : Evidence := .unknown
  deriving Repr

def Counterfactual.guard (c : Counterfactual) : Guard := .all [
  .fact "Bei Kenntnis der Sachlage hätte der Erklärende gerade diese Erklärung nicht abgegeben"
    c.wouldRefrainWithKnowledge [counterfactualSource],
  .fact "Das Unterbleiben ist bei verständiger Würdigung dieses Falls anzunehmen"
    c.decisionReasonableOnFacts [counterfactualSource]]

structure ErrorFacts where
  contentMisunderstood : Evidence := .unknown
  didNotIntendThisDeclaration : Evidence := .unknown
  propertyBearer : PropertyBearer := .unknown
  propertyMisunderstood : Evidence := .unknown
  essentialInDealings : Evidence := .unknown
  carrier : Carrier := .unknown
  carrierUsedForThisDeclaration : Evidence := .unknown
  transmittedIncorrectly : Evidence := .unknown
  alternative : Counterfactual := {}
  deriving Repr

inductive FraudActor where
  | attributableToRecipient | thirdParty | unknown | disputed
  deriving Repr

structure Knowledge where
  actuallyKnows : Evidence := .unknown
  oughtToKnow : Evidence := .unknown
  deriving Repr

def Knowledge.guard (knowledge : Knowledge) (subject fact : String) (source : String) : Guard :=
  .any [.fact s!"{subject} kannte {fact}" knowledge.actuallyKnows [source],
    .fact s!"{subject} musste {fact} kennen" knowledge.oughtToKnow [source]]

structure DirectAcquirer where
  person : String
  right : String
  acquiredDirectlyFromDeclaration : Evidence := .unknown
  knowledge : Knowledge := {}
  deriving Repr

structure FraudFacts where
  deceptiveConduct : Evidence := .unknown
  intentionallyDeceived : Evidence := .unknown
  causedDeclaration : Evidence := .unknown
  actor : FraudActor := .unknown
  recipientKnowledge : Knowledge := {}
  directAcquirer : Option DirectAcquirer := none
  deriving Repr

structure ThreatFacts where
  threateningConduct : Evidence := .unknown
  unlawful : Evidence := .unknown
  causedDeclaration : Evidence := .unknown
  deriving Repr

inductive EndSetting where
  | ordinary (unmodifiedCalendarEndApplies : Evidence)
  | determined (lastDay : Deadlines.Date) (legallyEstablished : Evidence)
  | unknown | disputed
  deriving Repr

structure ChallengeFacts where
  ground : Ground := .contentError
  concernsDirectAcquirer : Bool := false
  knowledgeOfError : Observation := .unknown
  fraudDiscovered : Observation := .unknown
  coercionEnded : Observation := .unknown
  dispatch : Observation := .unknown
  declarationEffective : Observation := .unknown
  addressedAbsentPerson : Evidence := .unknown
  timelyOnReceipt : Evidence := .unknown
  timelyOnDispatch : Evidence := .unknown
  finalTenYearEnd : EndSetting := .unknown
  finalAnnualEnd : EndSetting := .unknown
  deriving Repr

inductive LiabilityTrigger where
  | voidUnder118 | effectiveChallenge119 | effectiveChallenge120
  | other | unknown | disputed
  deriving Repr

/-- Bei feststehendem Schaden kann die Höhe offen bleiben. Beträge sind Cents
    in einer einheitlichen Währung. -/
inductive Loss where
  | established (amount : Option Nat)
  | noLoss | unknown | disputed
  deriving Repr

structure DamageFacts where
  claimant : String
  trigger : LiabilityTrigger := .unknown
  reliedOnValidity : Evidence := .unknown
  lossCausedByReliance : Evidence := .unknown
  relianceLossAttributable : Evidence := .unknown
  loss : Loss := .unknown
  validityInterest : Option Nat := none
  claimantKnowledge : Knowledge := {}
  deriving Repr

structure Facts where
  declaration : String := "Erklärung E"
  declarant : String := "Erklärender P"
  audience : Audience := .unknown
  asOf : Moment
  issued : Observation := .unknown
  applicableLaw : Evidence := .unknown
  errors : ErrorFacts := {}
  fraud : FraudFacts := {}
  threat : ThreatFacts := {}
  challenge : ChallengeFacts := {}
  damage : Option DamageFacts := none
  deriving Repr

inductive Outcome where
  | ground (ground : Ground)
  | dispatchFiction | timelyErrorChallenge | tenYearBar
  | annualStart | annualEnd | timelyFraudThreatChallenge | annualBar
  | relianceLiability | relianceExcluded | relianceAmount | relianceAward (cents : Nat)
  deriving Repr

def Outcome.text : Outcome → String
  | .ground cause => s!"Materieller Anfechtungsgrund aus {cause.label}."
  | .dispatchFiction => "Für die unverzüglich abgesandte und wirksam zugegangene Erklärung greift die Rechtzeitigkeitsfiktion."
  | .timelyErrorChallenge => "Die Anfechtung wegen Irrtums oder unrichtiger Übermittlung wahrt die geprüften Fristen."
  | .tenYearBar => "Die zehnjährige Ausschlussgrenze ist im geprüften Zeitpunkt erreicht."
  | .annualStart => "Das Ereignis für den Beginn der Jahresfrist ist belegt."
  | .annualEnd => "Der maßgebliche Endtag unter Berücksichtigung der anwendbaren Kalender- und Fristenregeln ist bestimmt."
  | .timelyFraudThreatChallenge => "Die Anfechtung wegen Täuschung oder Drohung wahrt die geprüften Fristen."
  | .annualBar => "Die Jahresfrist ist im geprüften Zeitpunkt abgelaufen."
  | .relianceLiability => "Haftungsgrund für Ersatz des Vertrauensschadens nach § 122."
  | .relianceExcluded => "Kenntnis oder fahrlässige Unkenntnis des Grundes schließt die Haftung aus."
  | .relianceAmount => "Höhe des nach § 122 begrenzten Ersatzes."
  | .relianceAward amount => s!"Ersatz nach § 122 begrenzt auf {amount} Cent."

def Facts.base (f : Facts) : Guard := .all [
  .check "Erklärender und Erklärung sind bezeichnet" (!f.declarant.isEmpty && !f.declaration.isEmpty),
  (match f.audience with
  | .specified recipient => .check "Erklärungsempfänger ist konkret von der erklärenden Person verschieden"
      (!recipient.isEmpty && recipient != f.declarant)
  | _ => .top),
  .fact "Zeitliche und sachliche Anwendbarkeit der ausgewerteten Normfassung" f.applicableLaw,
  f.issued.seen f.asOf "Abgabe der ausgewählten Willenserklärung"]

def ErrorFacts.essentialProperty (facts : ErrorFacts) : Guard :=
  let bearer := match facts.propertyBearer with
    | .person | .thing => .yes
    | .other => .no
    | .unknown => .unknown
    | .disputed => .disputed
  .all [.fact "Eigenschaft einer Person oder Sache" bearer [propertySource],
    .fact "Irrtum über gerade diese Eigenschaft bei Abgabe" facts.propertyMisunderstood [propertySource],
    .fact "Die Eigenschaft gilt im Verkehr als wesentlich" facts.essentialInDealings [propertySource]]

def ErrorFacts.wrongTransmission (facts : ErrorFacts) : Guard :=
  let carrier := match facts.carrier with
    | .messenger | .transmissionDevice => .yes
    | .outside => .no
    | .unknown => .unknown
    | .disputed => .disputed
  .all [.fact "Bote oder Einrichtung als Übermittlungsweg im Sinne von § 120" carrier [transmissionSource],
    .fact "Der Übermittlungsweg wurde für die konkrete Erklärung verwendet"
      facts.carrierUsedForThisDeclaration [transmissionSource],
    .fact "Gerade auf diesem Weg wurde die Erklärung unrichtig übermittelt"
      facts.transmittedIncorrectly [transmissionSource]]

def FraudFacts.causalFraud (facts : FraudFacts) : Guard := .all [
  .fact "Täuschungsverhalten" facts.deceptiveConduct [fraudSource],
  .fact "Arglist beim Täuschungsverhalten" facts.intentionallyDeceived [fraudSource],
  .fact "Die arglistige Täuschung bestimmte die Abgabe gerade dieser Erklärung"
    facts.causedDeclaration [fraudSource]]

def thirdFraudRestriction (f : Facts) : Guard :=
  let required := match f.audience with
    | .specified _ => .yes | .notRequired => .no | .unknown => .unknown | .disputed => .disputed
  let third := match f.fraud.actor with
    | .thirdParty => .yes | .attributableToRecipient => .no | .unknown => .unknown | .disputed => .disputed
  .all [.fact "Erklärung einem anderen gegenüber abzugeben" required [thirdFraudSource],
    .fact "Täuschender ist Dritter im Sinne von § 123 Abs. 2" third [thirdFraudSource]]

def ordinaryFraudGuard (f : Facts) : Guard := .all [f.fraud.causalFraud,
  .any [.deny (thirdFraudRestriction f),
    f.fraud.recipientKnowledge.guard "Der maßgebliche Empfänger im maßgeblichen Zeitpunkt"
      "die Täuschung" thirdFraudSource]]

def directAcquirerGuard (f : Facts) (holder : DirectAcquirer) : Guard :=
  let another := match f.audience with
    | .specified recipient => .check "Der Rechtserwerber ist eine andere Person als der Erklärungsempfänger"
        (!recipient.isEmpty && !holder.person.isEmpty && holder.person != recipient && holder.person != f.declarant)
    | .notRequired => .bottom
    | .unknown => .fact "Vom Erklärungsempfänger verschiedener Rechtserwerber" .unknown [directRightSource]
    | .disputed => .fact "Vom Erklärungsempfänger verschiedener Rechtserwerber" .disputed [directRightSource]
  .all [f.fraud.causalFraud, another,
    .check "Erworbenes Recht ist konkret bezeichnet" !holder.right.isEmpty,
    .fact s!"{holder.person} erwarb {holder.right} unmittelbar aus der Erklärung"
      holder.acquiredDirectlyFromDeclaration [directRightSource],
    holder.knowledge.guard holder.person "die Täuschung im maßgeblichen Zeitpunkt" directRightSource]

def groundGuard (f : Facts) (ground : Ground) : Guard :=
  let facts := match ground with
    | .contentError => .all [
      .fact "Irrtum über den Inhalt der Erklärung bei Abgabe" f.errors.contentMisunderstood [contentSource],
      f.errors.alternative.guard]
    | .declarationError => .all [
      .fact "Erklärender wollte eine Erklärung dieses Inhalts bei Abgabe überhaupt nicht abgeben"
        f.errors.didNotIntendThisDeclaration [actionSource], f.errors.alternative.guard]
    | .essentialProperty => .all [f.errors.essentialProperty, f.errors.alternative.guard]
    | .transmission => .all [f.errors.wrongTransmission, f.errors.alternative.guard]
    | .fraud => ordinaryFraudGuard f
    | .threat => .all [
        .fact "Drohung" f.threat.threateningConduct [threatSource],
        .fact "Drohung war widerrechtlich" f.threat.unlawful [threatSource],
        .fact "Die Drohung bestimmte die Abgabe gerade dieser Erklärung" f.threat.causedDeclaration [threatSource]]
  .all [f.base, facts]

def groundRule (f : Facts) (ground : Ground) : Branch Outcome :=
  let sources := if ground.errorBased then [ground.source, counterfactualSource]
    else if ground == .fraud then [fraudSource, thirdFraudSource] else [threatSource]
  ⟨s!"avoidance-ground-{reprStr ground}", sources, f.declaration, .ground ground,
    groundGuard f ground, f.issued.when?.bind Moment.tick?⟩

def directAcquirerRule (f : Facts) (holder : DirectAcquirer) : Branch Outcome :=
  ⟨"avoidance-direct-right-holder", [fraudSource, directRightSource],
    s!"{f.declaration} gegenüber {holder.person} hinsichtlich {holder.right}",
    .ground .fraud, .all [f.base, directAcquirerGuard f holder], f.issued.when?.bind Moment.tick?⟩

def selectedGround (f : Facts) : Guard :=
  if f.challenge.concernsDirectAcquirer && f.challenge.ground == .fraud then
    match f.fraud.directAcquirer with
    | some holder => .all [f.base, directAcquirerGuard f holder]
    | none => .fact "Unmittelbarer Rechtserwerber für die geprüfte Anfechtung festgestellt" .unknown [directRightSource]
  else groundGuard f f.challenge.ground

/-- Das Standardende ist eine Berechnung nach §§ 187, 188. Seine Anwendung
    verlangt eine Fallfeststellung zur Maßgeblichkeit ohne Anpassung. Ein
    angepasster Endtag ist ein eigenständiges, ausdrücklich belegtes Ergebnis. -/
def endDay (start : Deadlines.Date) (years : Nat) (setting : EndSetting) : Option Deadlines.Date × Guard :=
  let standard := (Deadlines.periodEnd start .event (.years years)).toOption.map (·.lastDay)
  match setting with
  | .ordinary recognized =>
    (standard, .all [
      .check "Reguläres Kalenderende berechnet" standard.isSome,
      .fact (standard.elim "Rechnerisches Kalenderende ist rechtlich maßgeblich"
        (fun day => s!"Reguläres Kalenderende {Deadlines.dateText day} ist rechtlich maßgeblich")) recognized])
  | .determined last recognized =>
    (some last, .all [
      .check "Festgestelltes Ende wahrt mindestens die reguläre Kalenderdauer"
        (standard.any fun calendarEnd => (compare calendarEnd last).isLE),
      .fact s!"Rechtlich festgestellter maßgeblicher Endtag {Deadlines.dateText last}" recognized])
  | .unknown => (none, .fact "Rechtlich maßgeblicher Endtag" .unknown)
  | .disputed => (none, .fact "Rechtlich maßgeblicher Endtag" .disputed)

private def pendingEnd (recognized : Guard) : Guard :=
  let unresolved := Guard.fact "Rechtlich geklärter Endtag für die Fristprüfung" .unknown
  if recognized.established false then unresolved else .all [recognized, unresolved]

def withinEnd (endDate : Option Deadlines.Date × Guard) (when : Moment) : Guard :=
  match endDate with
  | (some lastDay, recognized) =>
    if recognized.established then .all [recognized,
        .check s!"Prüftag {Deadlines.dateText when.day} liegt spätestens am Endtag {Deadlines.dateText lastDay}"
          ((compare when.day lastDay).isLE)]
    else pendingEnd recognized
  | (none, recognized) => pendingEnd recognized

def afterEnd (endDate : Option Deadlines.Date × Guard) (when : Moment) : Guard :=
  match endDate with
  | (some lastDay, recognized) =>
    if recognized.established then .all [recognized,
        .check s!"Prüftag {Deadlines.dateText when.day} liegt nach dem Endtag {Deadlines.dateText lastDay}"
          (compare when.day lastDay == .gt)]
    else pendingEnd recognized
  | (none, recognized) => pendingEnd recognized

private def datedEnd (start : Observation) (years : Nat) (setting : EndSetting) : Option Deadlines.Date × Guard :=
  match start with
  | .occurred time => endDay time.day years setting
  | .disputed => (none, .fact "Beginn für die Kalenderberechnung" .disputed)
  | _ => (none, .fact "Beginn für die Kalenderberechnung" .unknown)

def acceptedChallenge (f : Facts) : Guard := .all [
  f.challenge.declarationEffective.seen f.asOf
    "Wirksamer Zugang der Anfechtungserklärung beim rechtlich erforderlichen Gegner",
  eventsOrdered f.issued f.challenge.declarationEffective]

def tenYearEnd (f : Facts) : Option Deadlines.Date × Guard :=
  datedEnd f.issued 10 f.challenge.finalTenYearEnd

def tenYearOpen (f : Facts) (point : Moment) : Guard := withinEnd (tenYearEnd f) point

def tenYearBarRule (f : Facts) : Branch Outcome :=
  let point := f.challenge.declarationEffective.when?.getD f.asOf
  let source := if f.challenge.ground.errorBased then errorLimitSource else fraudThreatLimitSource
  ⟨"avoidance-ten-year-bar", [source], f.declaration, .tenYearBar, .all [
    selectedGround f, .check "Ausschlussgrenze wird bis zum Bezugspunkt geprüft" (point.noLaterThan f.asOf),
    afterEnd (tenYearEnd f) point], point.tick?⟩

private def withinWhen (limit : Option Deadlines.Date × Guard) (event : Observation) : Guard :=
  match event with
  | .occurred time => withinEnd limit time
  | _ => .fact "Zeitpunkt für den Vergleich mit dem Kalenderende" .unknown

private def beforeTrigger (trigger act : Observation) (description : String) (source : String) : Guard :=
  match trigger, act with
  | .occurred start, .occurred declared =>
    .check (description ++ " lag beim Wirksamwerden der Anfechtung noch nicht vor")
      (!start.noLaterThan declared)
  | .absent, .occurred _ => .fact (description ++ " lag bis zum Prüfzeitpunkt noch nicht vor") .yes [source]
  | .disputed, _ => .fact (description ++ " vor dem Wirksamwerden der Anfechtung") .disputed [source]
  | _, _ => .fact (description ++ " vor dem Wirksamwerden der Anfechtung") .unknown [source]

def promptDispatchGuard (f : Facts) : Guard :=
  let c := f.challenge
  .all [
    .check "Bei §§ 119 oder 120 liegt eine Irrtumsanfechtung vor" c.ground.errorBased,
    selectedGround f,
    c.knowledgeOfError.seen f.asOf "Tatsächliche Kenntnis des Anfechtungsgrundes" [promptSource],
    .fact "Die Anfechtungserklärung wurde einem Abwesenden gegenüber abgegeben"
      c.addressedAbsentPerson [dispatchSource],
    c.dispatch.seen f.asOf "Absendung der konkreten Anfechtungserklärung" [dispatchSource],
    eventsOrdered f.issued c.knowledgeOfError,
    eventsOrdered c.knowledgeOfError c.dispatch,
    eventsOrdered c.dispatch c.declarationEffective,
    .fact "Die Absendung erfolgte nach Kenntniserlangung ohne schuldhaftes Zögern"
      c.timelyOnDispatch [dispatchSource, promptSource],
    acceptedChallenge f,
    withinWhen (tenYearEnd f) c.declarationEffective]

def dispatchRule (f : Facts) : Branch Outcome :=
  ⟨"avoidance-prompt-dispatch", [dispatchSource, promptSource, errorLimitSource], f.declaration,
    .dispatchFiction, promptDispatchGuard f, f.challenge.dispatch.when?.bind Moment.tick?⟩

def errorTimelyRule (f : Facts) : Branch Outcome :=
  let c := f.challenge
  let promptlyReceived := Guard.all [
    c.knowledgeOfError.seen f.asOf "Tatsächliche Kenntnis des Anfechtungsgrundes" [promptSource],
    eventsOrdered f.issued c.knowledgeOfError, eventsOrdered c.knowledgeOfError c.declarationEffective,
    .fact "Wirksamwerden der Anfechtungserklärung erfolgte nach Kenntniserlangung ohne schuldhaftes Zögern"
      c.timelyOnReceipt [promptSource]]
  ⟨"avoidance-error-timely", [promptSource, dispatchSource, errorLimitSource], f.declaration,
    .timelyErrorChallenge, .all [
      .check "Ausgewählter Grund nach §§ 119 oder 120" c.ground.errorBased,
      selectedGround f, acceptedChallenge f, withinWhen (tenYearEnd f) c.declarationEffective,
      .any [promptlyReceived, promptDispatchGuard f,
        beforeTrigger c.knowledgeOfError c.declarationEffective "Tatsächliche Kenntnis des Irrtums" promptSource]],
    c.declarationEffective.when?.bind Moment.tick?⟩

def annualStart (c : ChallengeFacts) : Observation × String :=
  match c.ground with
  | .fraud => (c.fraudDiscovered, discoverySource)
  | .threat => (c.coercionEnded, coercionEndSource)
  | _ => (.absent, yearSource)

def annualEnd (c : ChallengeFacts) : Option Deadlines.Date × Guard :=
  datedEnd (annualStart c).1 1 c.finalAnnualEnd

def annualStartGuard (f : Facts) : Guard :=
  let (event, source) := annualStart f.challenge
  let label := if f.challenge.ground == .fraud then "Entdeckung der arglistigen Täuschung"
    else "Tatsächliches Ende der Zwangslage"
  .all [
    .check "§ 124 erfasst die ausgewählte Anfechtung nach § 123" !f.challenge.ground.errorBased,
    selectedGround f,
    event.seen f.asOf label [source], eventsOrdered f.issued event]

def annualStartRule (f : Facts) : Branch Outcome :=
  let (event, source) := annualStart f.challenge
  ⟨"avoidance-annual-start", [source], f.declaration, .annualStart,
    annualStartGuard f, event.when?.bind Moment.tick?⟩

def adjustedAnnualEndRule (f : Facts) : Branch Outcome :=
  ⟨"avoidance-annual-end", [adjustmentSource], f.declaration, .annualEnd, .all [
    annualStartGuard f, (annualEnd f.challenge).2], none⟩

def annualTimelyRule (f : Facts) : Branch Outcome :=
  let c := f.challenge
  let (trigger, source) := annualStart c
  let running := Guard.all [annualStartGuard f, eventsOrdered trigger c.declarationEffective,
    withinWhen (annualEnd c) c.declarationEffective]
  let notStarted := beforeTrigger trigger c.declarationEffective "Fristauslösendes Ereignis" source
  ⟨"avoidance-annual-timely", [yearSource, source, adjustmentSource, fraudThreatLimitSource],
    f.declaration, .timelyFraudThreatChallenge, .all [
      .check "§ 124 erfasst die ausgewählte Anfechtung nach § 123" !c.ground.errorBased,
      selectedGround f, acceptedChallenge f, .any [running, notStarted],
      withinWhen (tenYearEnd f) c.declarationEffective], c.declarationEffective.when?.bind Moment.tick?⟩

def annualBarRule (f : Facts) : Branch Outcome :=
  let point := f.challenge.declarationEffective.when?.getD f.asOf
  ⟨"avoidance-annual-bar", [yearSource, (annualStart f.challenge).2, adjustmentSource],
    f.declaration, .annualBar, .all [annualStartGuard f,
      .check "Ablauf der Jahresfrist wird bis zum Bezugspunkt geprüft" (point.noLaterThan f.asOf),
      afterEnd (annualEnd f.challenge) point], point.tick?⟩

def LiabilityTrigger.evidence : LiabilityTrigger → Evidence
  | .voidUnder118 | .effectiveChallenge119 | .effectiveChallenge120 => .yes
  | .other => .no
  | .unknown => .unknown
  | .disputed => .disputed

def liableRecipient (f : Facts) (damage : DamageFacts) : Guard :=
  let eligible := match f.audience with
    | .specified recipient => .check "Anspruchsteller ist der erforderliche Erklärungsempfänger"
        (!recipient.isEmpty && damage.claimant == recipient)
    | .notRequired => .check "Bei Erklärung ohne vorgeschriebenen Empfänger ist der Beschädigte Dritter"
        (damage.claimant != f.declarant)
    | .unknown => .fact "Rechtliche Empfängerrolle des Anspruchstellers" .unknown [damageSource]
    | .disputed => .fact "Rechtliche Empfängerrolle des Anspruchstellers" .disputed [damageSource]
  .all [.check "Anspruchsteller und Erklärender sind verschiedene bezeichnete Personen"
    (!damage.claimant.isEmpty && damage.claimant != f.declarant), eligible]

def Loss.present : Loss → Guard
  | .established (some amount) => .check "Konkreter Vermögensschaden in positiver Höhe" (amount > 0)
  | .established none => .fact "Positiver Vermögensschaden feststehend, Höhe offen" .yes [damageSource]
  | .noLoss => .fact "Konkreter Vermögensschaden aus dem Vertrauen" .no [damageSource]
  | .unknown => .fact "Konkreter Vermögensschaden aus dem Vertrauen" .unknown [damageSource]
  | .disputed => .fact "Konkreter Vermögensschaden aus dem Vertrauen" .disputed [damageSource]

def Loss.amount? : Loss → Option Nat
  | .established value => value
  | _ => none

def damagesGround (f : Facts) (damage : DamageFacts) : Guard := .all [f.base,
  .fact s!"Bezeichneter Haftungstatbestand {reprStr damage.trigger} liegt für diese Erklärung vor"
    damage.trigger.evidence [damageSource],
  liableRecipient f damage, damage.loss.present,
  .fact "Beschädigter vertraute auf die Gültigkeit gerade dieser Erklärung"
    damage.reliedOnValidity [damageSource],
  .fact "Gerade das Vertrauen auf die Gültigkeit verursachte den konkreten Vermögensnachteil"
    damage.lossCausedByReliance [damageSource],
  .fact "Der Vertrauensschaden ist dem bezeichneten Haftungstatbestand rechtlich zuzurechnen"
    damage.relianceLossAttributable [damageSource]]

def relianceLiabilityRule (f : Facts) (damage : DamageFacts) : Branch Outcome :=
  ⟨"avoidance-reliance-liability", [damageSource, knowledgeSource], damage.claimant,
    .relianceLiability, .all [damagesGround f damage,
      .deny (damage.claimantKnowledge.guard damage.claimant
        "den Grund der Nichtigkeit oder Anfechtbarkeit im maßgeblichen Zeitpunkt" knowledgeSource)], none⟩

def relianceExclusionRule (f : Facts) (damage : DamageFacts) : Branch Outcome :=
  ⟨"avoidance-reliance-excluded", [knowledgeSource], damage.claimant, .relianceExcluded, .all [
    damagesGround f damage, damage.claimantKnowledge.guard damage.claimant
      "den Grund der Nichtigkeit oder Anfechtbarkeit im maßgeblichen Zeitpunkt" knowledgeSource], none⟩

def lossCap (loss validityInterest : Nat) : Nat := min loss validityInterest

def relianceCapRule (f : Facts) (damage : DamageFacts) : Branch Outcome :=
  let loss := damage.loss.amount?
  let interest := damage.validityInterest
  let base := relianceLiabilityRule f damage
  ⟨"avoidance-reliance-cap", [damageSource, capSource, knowledgeSource], damage.claimant,
    match loss, interest with
    | some value, some limit => .relianceAward (lossCap value limit)
    | _, _ => .relianceAmount,
    .all [base.guard,
      loss.elim (.fact "Nettobetrag des zurechenbaren Vertrauensschadens" .unknown [capSource])
        (fun value => .fact s!"Festgestellter Vertrauensschaden {value} Cent" .yes [capSource]),
      interest.elim (.fact "Nettobetrag des Interesses an der Gültigkeit" .unknown [capSource])
        (fun value => .fact s!"Festgestelltes Gültigkeitsinteresse {value} Cent" .yes [capSource]) ], none⟩

theorem lossCapBounds (loss validityInterest : Nat) :
    lossCap loss validityInterest ≤ loss ∧ lossCap loss validityInterest ≤ validityInterest :=
  ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩

def branches (f : Facts) : List (Branch Outcome) :=
  let grounds := [.contentError, .declarationError, .essentialProperty, .transmission, .fraud, .threat]
  let direct := f.fraud.directAcquirer.toList.map (directAcquirerRule f)
  let deadlines := if f.challenge.ground.errorBased then [dispatchRule f, errorTimelyRule f]
    else [annualStartRule f, adjustedAnnualEndRule f, annualTimelyRule f, annualBarRule f]
  let damage := f.damage.toList.flatMap fun claim =>
    [relianceLiabilityRule f claim, relianceExclusionRule f claim, relianceCapRule f claim]
  grounds.map (groundRule f) ++ direct ++ deadlines ++ [tenYearBarRule f] ++ damage

private def report (id description : String) (f : Facts) : PackageCase :=
  { id, description, asOf := f.asOf.tick?, findings := (branches f).map (Branch.map Outcome.text) }

theorem dispatchNeedsEffectiveReceipt (f : Facts) (lost : f.challenge.declarationEffective = .absent) :
    (dispatchRule f).supported = false := by
  simp [dispatchRule, Branch.supported, promptDispatchGuard, acceptedChallenge, lost,
    Observation.seen, Guard.all, Guard.established, Guard.fact]

theorem dispatchCannotPassTenYears (f : Facts) (delivery : Moment)
    (arrived : f.challenge.declarationEffective = .occurred delivery)
    (outside : (tenYearOpen f delivery).established = false) :
    (dispatchRule f).supported = false := by
  simp [dispatchRule, Branch.supported, promptDispatchGuard, arrived, withinWhen,
    Guard.all, Guard.established, tenYearOpen] at outside ⊢
  simp [outside]

theorem thirdPartyFraudNeedsRecipientKnowledge (f : Facts) (recipient : String)
    (required : f.audience = .specified recipient) (third : f.fraud.actor = .thirdParty)
    (notKnown : f.fraud.recipientKnowledge.actuallyKnows = .no)
    (notNegligent : f.fraud.recipientKnowledge.oughtToKnow = .no) :
    (groundRule f .fraud).supported = false := by
  simp [groundRule, Branch.supported, groundGuard, ordinaryFraudGuard, thirdFraudRestriction,
    Knowledge.guard, required, third, notKnown, notNegligent, Guard.all, Guard.any, Guard.deny,
    Guard.established, Guard.fact]

theorem indirectAcquisitionInsufficient (f : Facts) (holder : DirectAcquirer)
    (indirect : holder.acquiredDirectlyFromDeclaration = .no) :
    (directAcquirerRule f holder).supported = false := by
  simp [directAcquirerRule, directAcquirerGuard, Branch.supported, indirect, Guard.all,
    Guard.established, Guard.fact]

theorem knowledgeBlocksRelianceLiability (f : Facts) (damage : DamageFacts)
    (known : damage.claimantKnowledge.actuallyKnows = .yes) :
    (relianceLiabilityRule f damage).supported = false := by
  simp [relianceLiabilityRule, Branch.supported, Knowledge.guard, known, Guard.all, Guard.any,
    Guard.deny, Guard.established, Guard.fact]

private def instant (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal)
    (second : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day, second⟩

private def base : Facts := {
  asOf := instant 2026 3 20
  issued := .occurred (instant 2016 3 9)
  applicableLaw := .yes
  audience := .specified "Empfänger G"
  errors := { alternative := ⟨.yes, .yes⟩ }
  challenge := { finalTenYearEnd := .ordinary .yes } }

private def content : Facts := { base with errors := { base.errors with contentMisunderstood := .yes } }
private def declarationError : Facts := {
  base with errors := { base.errors with didNotIntendThisDeclaration := .yes } }
private def unreasonable : Facts := {
  content with errors := { content.errors with alternative := ⟨.yes, .no⟩ } }
private def counterfactualOpen : Facts := {
  content with errors := { content.errors with alternative := ⟨.unknown, .yes⟩ } }
private def property : Facts := {
  base with
  errors := { base.errors with
    propertyBearer := .thing
    propertyMisunderstood := .yes
    essentialInDealings := .yes } }
private def propertyNonessential : Facts := {
  property with errors := { property.errors with essentialInDealings := .no } }
private def transmission : Facts := {
  base with
  errors := { base.errors with
    carrier := .messenger
    carrierUsedForThisDeclaration := .yes
    transmittedIncorrectly := .yes } }
private def noCarrier : Facts := { transmission with errors := { transmission.errors with carrier := .outside } }

private def directPrompt : Facts := { content with
  challenge := { content.challenge with
    knowledgeOfError := .occurred (instant 2026 3 6 28800)
    declarationEffective := .occurred (instant 2026 3 6 36000)
    addressedAbsentPerson := .no
    timelyOnReceipt := .yes } }
private def dispatch : Facts := { content with
  challenge := { content.challenge with
    knowledgeOfError := .occurred (instant 2026 2 27 28800)
    dispatch := .occurred (instant 2026 2 27 30600)
    declarationEffective := .occurred (instant 2026 3 9 36000)
    addressedAbsentPerson := .yes
    timelyOnDispatch := .yes
    timelyOnReceipt := .no } }
private def lostDispatch : Facts := {
  dispatch with challenge := { dispatch.challenge with declarationEffective := .absent } }
private def dispatchAfterCutoff : Facts := {
  dispatch with challenge := { dispatch.challenge with declarationEffective := .occurred (instant 2026 3 10) } }
private def knowledgeOpen : Facts := {
  directPrompt with challenge := { directPrompt.challenge with knowledgeOfError := .unknown } }
private def cutoffOpen : Facts := {
  dispatchAfterCutoff with challenge := { dispatchAfterCutoff.challenge with finalTenYearEnd := .ordinary .no } }

private def fraud : Facts := { base with
  fraud := {
    deceptiveConduct := .yes, intentionallyDeceived := .yes, causedDeclaration := .yes,
    actor := .attributableToRecipient },
  challenge := { base.challenge with ground := .fraud } }
private def thirdFraud : Facts := {
  fraud with fraud := { fraud.fraud with actor := .thirdParty, recipientKnowledge := ⟨.no, .yes⟩ } }
private def thirdFraudUnknown : Facts := {
  thirdFraud with fraud := { thirdFraud.fraud with recipientKnowledge := ⟨.no, .unknown⟩ } }
private def thirdFraudExcluded : Facts := {
  thirdFraud with fraud := { thirdFraud.fraud with recipientKnowledge := ⟨.no, .no⟩ } }
private def directHolder : DirectAcquirer := ⟨"Dritter D", "unmittelbare Leistungsforderung", .yes, ⟨.yes, .no⟩⟩
private def indirectHolder : DirectAcquirer := { directHolder with acquiredDirectlyFromDeclaration := .no }
private def mistakenHolder : DirectAcquirer := { directHolder with knowledge := ⟨.no, .no⟩ }
private def withHolder (holder : DirectAcquirer) : Facts := { thirdFraudExcluded with
  fraud := { thirdFraudExcluded.fraud with directAcquirer := some holder } }

private def annualFraud : Facts := { fraud with
  challenge := { fraud.challenge with
    fraudDiscovered := .occurred (instant 2025 3 6)
    declarationEffective := .occurred (instant 2026 3 6 48000)
    finalAnnualEnd := .ordinary .yes } }
private def annualFraudLate : Facts := { annualFraud with
  challenge := { annualFraud.challenge with
    dispatch := .occurred (instant 2026 3 5)
    timelyOnDispatch := .yes
    addressedAbsentPerson := .yes
    declarationEffective := .occurred (instant 2026 3 7) } }
private def annualFraudAdjustmentOpen : Facts := { annualFraudLate with challenge := {
  annualFraudLate.challenge with finalAnnualEnd := .unknown } }
private def annualFraudAdjusted : Facts := { annualFraudLate with
  challenge := { annualFraudLate.challenge with
    finalAnnualEnd := .determined (instant 2026 3 9).day .yes
    declarationEffective := .occurred (instant 2026 3 9) } }
private def annualAfterCutoff : Facts := { annualFraud with
  challenge := { annualFraud.challenge with
    fraudDiscovered := .occurred (instant 2025 3 10)
    declarationEffective := .occurred (instant 2026 3 10) } }
private def annualThreat : Facts := { base with
  threat := ⟨.yes, .yes, .yes⟩
  challenge := { base.challenge with
    ground := .threat
    coercionEnded := .occurred (instant 2025 3 6)
    fraudDiscovered := .occurred (instant 2021 3 6)
    declarationEffective := .occurred (instant 2026 3 6 48000)
    finalAnnualEnd := .ordinary .yes } }
private def threatOngoing : Facts := { annualThreat with challenge := {
  annualThreat.challenge with coercionEnded := .absent } }
private def threatEndOpen : Facts := { annualThreat with challenge := {
  annualThreat.challenge with coercionEnded := .unknown } }
private def lawfulThreat : Facts := { annualThreat with threat := { annualThreat.threat with unlawful := .no } }

private def damage : DamageFacts := {
  claimant := "Empfänger G"
  trigger := .effectiveChallenge119
  reliedOnValidity := .yes
  lossCausedByReliance := .yes
  relianceLossAttributable := .yes
  loss := .established (some 12500)
  validityInterest := some 7000
  claimantKnowledge := ⟨.no, .no⟩ }

private def baseWithDamage (claim : DamageFacts) : Facts := { base with damage := some claim }
private def negligent : DamageFacts := { damage with claimantKnowledge := ⟨.no, .yes⟩ }
private def possibleKnowledge : DamageFacts := { damage with claimantKnowledge := ⟨.unknown, .no⟩ }
private def claimThird : DamageFacts := { damage with claimant := "Dritter D", trigger := .voidUnder118 }

private def unresolved (branch : Branch Outcome) : Bool :=
  !branch.guard.established && !branch.guard.established false

theorem errorGroundCases :
    (groundRule content .contentError).supported = true ∧
    (groundRule declarationError .declarationError).supported = true ∧
    (groundRule unreasonable .contentError).guard.established false = true ∧
    unresolved (groundRule counterfactualOpen .contentError) = true ∧
    (groundRule property .essentialProperty).supported = true ∧
    (groundRule propertyNonessential .essentialProperty).guard.established false = true ∧
    (groundRule transmission .transmission).supported = true ∧
    (groundRule noCarrier .transmission).guard.established false = true := by decide

theorem promptAndEndCases :
    (errorTimelyRule directPrompt).supported = true ∧
    (dispatchRule dispatch).supported = true ∧
    (errorTimelyRule dispatch).supported = true ∧
    (dispatchRule lostDispatch).guard.established false = true ∧
    (errorTimelyRule lostDispatch).guard.established false = true ∧
    (tenYearBarRule dispatchAfterCutoff).supported = true ∧
    (dispatchRule dispatchAfterCutoff).guard.established false = true ∧
    unresolved (errorTimelyRule knowledgeOpen) = true ∧
    unresolved (errorTimelyRule cutoffOpen) = true ∧
    unresolved (tenYearBarRule cutoffOpen) = true := by decide

theorem fraudAndThreatCases :
    (groundRule fraud .fraud).supported = true ∧
    (groundRule thirdFraud .fraud).supported = true ∧
    (groundRule thirdFraudExcluded .fraud).guard.established false = true ∧
    unresolved (groundRule thirdFraudUnknown .fraud) = true ∧
    (directAcquirerRule (withHolder directHolder) directHolder).supported = true ∧
    (directAcquirerRule (withHolder indirectHolder) indirectHolder).guard.established false = true ∧
    (directAcquirerRule (withHolder mistakenHolder) mistakenHolder).guard.established false = true ∧
    (groundRule annualThreat .threat).supported = true ∧
    (groundRule lawfulThreat .threat).guard.established false = true := by decide

theorem annualWindowCases :
    (annualStartRule annualFraud).supported = true ∧
    (annualTimelyRule annualFraud).supported = true ∧
    (annualBarRule annualFraudLate).supported = true ∧
    (annualTimelyRule annualFraudLate).guard.established false = true ∧
    unresolved (annualTimelyRule annualFraudAdjustmentOpen) = true ∧
    (adjustedAnnualEndRule annualFraudAdjusted).supported = true ∧
    (annualTimelyRule annualFraudAdjusted).supported = true ∧
    (tenYearBarRule annualAfterCutoff).supported = true ∧
    (annualTimelyRule annualAfterCutoff).guard.established false = true ∧
    (annualStartRule annualThreat).supported = true ∧
    (annualTimelyRule annualThreat).supported = true ∧
    (annualStartRule threatOngoing).guard.established false = true ∧
    (annualTimelyRule threatOngoing).supported = true ∧
    unresolved (annualStartRule threatEndOpen) = true := by decide

theorem relianceCases :
    (relianceLiabilityRule base damage).supported = true ∧
    (relianceCapRule base damage).supported = true ∧
    (relianceCapRule base damage).outcome.text = "Ersatz nach § 122 begrenzt auf 7000 Cent." ∧
    (relianceLiabilityRule base { damage with trigger := .effectiveChallenge120 }).supported = true ∧
    (relianceLiabilityRule { base with audience := .notRequired } claimThird).supported = true ∧
    (relianceLiabilityRule base claimThird).guard.established false = true ∧
    (relianceLiabilityRule base {damage with trigger := .other}).guard.established false = true ∧
    (relianceLiabilityRule base {damage with lossCausedByReliance := .no}).guard.established false = true ∧
    (relianceExclusionRule base negligent).supported = true ∧
    (relianceLiabilityRule base negligent).guard.established false = true ∧
    unresolved (relianceLiabilityRule base possibleKnowledge) = true ∧
    unresolved (relianceCapRule base {damage with validityInterest := none}) = true := by decide

def package : Package := {
  id := "avoidance-grounds"
  title := "Anfechtungsgründe, Fristen und Vertrauensschaden (§§ 119–124 BGB)"
  cases := [
    report "AG-INHALT" "Der Erklärende irrt bei Abgabe über die Bedeutung seiner Erklärung und hätte sie bei verständiger Würdigung unterlassen." content,
    report "AG-ERKLAERUNG" "Der Erklärende verschreibt sich und wollte die Erklärung dieses Inhalts überhaupt nicht abgeben." declarationError,
    report "AG-KONTRAFAKTISCH-NEG" "Der Irrtum ist belegt. Bei verständiger Würdigung wäre die Erklärung dennoch abgegeben worden." unreasonable,
    report "AG-KONTRAFAKTISCH-OFFEN" "Ob der Erklärende bei Kenntnis der Sachlage anders entschieden hätte, ist offen." counterfactualOpen,
    report "AG-EIGENSCHAFT" "Der Irrtum betrifft eine im Verkehr wesentliche Eigenschaft der bezeichneten Sache." property,
    report "AG-EIGENSCHAFT-UNWESENTLICH" "Der Erklärende hat sich über eine im Verkehr unwesentliche Eigenschaft geirrt." propertyNonessential,
    report "AG-UEBERMITTLUNG" "Der für die Erklärung verwendete Bote übermittelt sie unrichtig. Die Erklärung wäre bei Kenntnis und verständiger Würdigung unterblieben." transmission,
    report "AG-KEIN-BOTE" "Die zusätzliche Person war weder Bote noch Übermittlungseinrichtung im Sinne des § 120." noCarrier,
    report "AG-KENNTNIS-RECHTZEITIG" "Die Erklärung zur Anfechtung wird nach tatsächlicher Kenntnis ohne schuldhaftes Zögern wirksam." directPrompt,
    report "AG-ABSENDEN" "Nach Kenntnis am 27.2.2026 unverzüglich an den Abwesenden abgesandt. Wirksamer Zugang am 9.3.2026 am maßgeblichen letzten Tag." dispatch,
    report "AG-ABSENDEN-VERLOREN" "Unverzüglich abgesandt. Die Anfechtungserklärung ist verloren gegangen und bis zum Prüfzeitpunkt nicht wirksam geworden." lostDispatch,
    report "AG-ABSOLUT-IRRTUM" "Abgabe am 9.3.2016, letzter maßgeblicher Tag 9.3.2026. Rechtzeitige Absendung, aber Zugang erst am 10.3.2026." dispatchAfterCutoff,
    report "AG-KENNTNIS-OFFEN" "Wirksamer Zugang ist belegt. Der Zeitpunkt tatsächlicher Kenntnis bleibt offen." knowledgeOpen,
    report "AG-ENDTAG-OFFEN" "Das unveränderte Kalenderende ist nicht maßgeblich. Eine abweichende Grenze wurde noch nicht ermittelt." cutoffOpen,
    report "AG-TAEUSCHUNG" "Die dem Erklärungsempfänger zuzurechnende arglistige Täuschung hat die Abgabe der Erklärung verursacht." fraud,
    report "AG-DRITTAEUSCHUNG" "Ein Dritter täuscht arglistig. Der maßgebliche Empfänger musste die Täuschung kennen." thirdFraud,
    report "AG-DRITTAEUSCHUNG-OFFEN" "Ein Dritter täuscht. Der Empfänger wusste nichts davon. Ob er die Täuschung kennen musste, ist offen." thirdFraudUnknown,
    report "AG-DRITTAEUSCHUNG-UNBEKANNT" "Weder kannte der maßgebliche Empfänger die Täuschung des Dritten, noch musste er sie kennen." thirdFraudExcluded,
    report "AG-DIREKTRECHT" "D erwirbt die bezeichnete Forderung unmittelbar aus der Erklärung und kennt die Täuschung. Der eigentliche Empfänger kennt sie nicht." (withHolder directHolder),
    report "AG-INDIREKTRECHT" "D kennt die Täuschung, erwirbt eine Forderung jedoch nur mittelbar." (withHolder indirectHolder),
    report "AG-DIREKTRECHT-GUTGLAEUBIG" "D erwirbt ein Recht unmittelbar, kennt die Täuschung nicht und muss sie nicht kennen." (withHolder mistakenHolder),
    report "AG-JAHRESENDE" "Täuschung entdeckt am 6.3.2025. Wirksame Anfechtung am regulär maßgeblichen Endtag 6.3.2026." annualFraud,
    report "AG-JAHR-VERSPAETET" "Am 5.3.2026 abgesandt, nach Fristende am 7.3.2026 zugegangen." annualFraudLate,
    report "AG-JAHR-HEMMUNG-OFFEN" "Der Endtag bleibt offen. Mögliche Wirkungen aus §§ 206, 210 und 211 sind noch zu klären." annualFraudAdjustmentOpen,
    report "AG-JAHR-ENDTAG-FESTGESTELLT" "Der verlängerte Endtag 9.3.2026 nach entsprechenden Fristregeln ist fallbezogen rechtlich festgestellt. Die Erklärung wird an diesem Tag wirksam." annualFraudAdjusted,
    report "AG-ABSOLUT-TÄUSCHUNG" "Die Jahresfrist läuft bis 10.3.2026. Die zehnjährige Ausschlussgrenze ist seit diesem Tag erreicht." annualAfterCutoff,
    report "AG-DROHUNG-ENDE" "Die widerrechtliche Drohung hat die Abgabe verursacht. Die Zwangslage endete am 6.3.2025." annualThreat,
    report "AG-DROHUNG-FORTDAUER" "Die Zwangslage dauert an. Die Anfechtungserklärung wurde vor Ablauf der absoluten Grenze wirksam." threatOngoing,
    report "AG-DROHUNG-ENDE-OFFEN" "Die Drohung ist belegt. Ob und wann die Zwangslage endete, bleibt offen." threatEndOpen,
    report "AG-DROHUNG-RECHTMAESSIG" "Die Drohung beeinflusste die Abgabe, war im beschriebenen Fall jedoch nicht widerrechtlich." lawfulThreat,
    report "AG-HAFTUNG-DECKEL" "Wirksame Irrtumsanfechtung. Vertrauensschaden des gutgläubigen Empfängers 125 Euro und Gültigkeitsinteresse 70 Euro." (baseWithDamage damage),
    report "AG-HAFTUNG-UEBERMITTLUNG" "Die Anfechtung nach § 120 ist als wirksam belegt. Der gutgläubige Empfänger erleidet einen zurechenbaren Vertrauensschaden." (baseWithDamage {damage with trigger := .effectiveChallenge120}),
    report "AG-HAFTUNG-DRITTER" "Nichtige Erklärung nach § 118 ohne vorgeschriebenen Empfänger. Ein gutgläubiger Dritter erleidet einen zurechenbaren Vertrauensschaden." {
      baseWithDamage claimThird with audience := .notRequired },
    report "AG-HAFTUNG-FALSCHER-EMPFAENGER" "Bei Erklärung mit vorgeschriebenem Empfänger erleidet ein anderer Dritter den Schaden." (baseWithDamage claimThird),
    report "AG-HAFTUNG-GRUND-123" "Die einzige festgestellte Anfechtung ist auf § 123 gestützt." (baseWithDamage {damage with trigger := .other}),
    report "AG-HAFTUNG-KAUSALITAET-NEG" "Der Vermögensnachteil ist eingetreten. Er beruht nach der Fallfeststellung auf einem anderen Grund als dem Vertrauen." (baseWithDamage {damage with lossCausedByReliance := .no}),
    report "AG-HAFTUNG-GEGENKENNTNIS" "Der Anspruchsteller musste den Grund der Anfechtbarkeit kennen." (baseWithDamage negligent),
    report "AG-HAFTUNG-GEGENKENNTNIS-OFFEN" "Ob der Anspruchsteller den Grund der Anfechtbarkeit kannte, bleibt offen. Fahrlässige Unkenntnis ist nicht belegt." (baseWithDamage possibleKnowledge),
    report "AG-HAFTUNG-HOEHE-OFFEN" "Der Anspruchsgrund und der Vertrauensschaden sind festgestellt. Der Betrag des Gültigkeitsinteresses bleibt offen." (baseWithDamage {damage with validityInterest := none}) ] }

end GermanLegalLean.BGB.AvoidanceGrounds
