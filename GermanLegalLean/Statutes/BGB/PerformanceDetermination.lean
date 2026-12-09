import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.PerformanceDetermination

open PerformanceBreach (Occurrence Record LastAllowed)

abbrev partyEquitySource := "bgb.315.1.1.party-equity-default"
abbrev partyDeliverySource := "bgb.315.2.1.to-other-party"
abbrev partyBindingSource := "bgb.315.3.1.party-equitable-binding"
abbrev partyJudgmentSource := "bgb.315.3.2.unfair-judicial-determination"
abbrev partyDelaySource := "bgb.315.3.2.delayed-judicial-determination"
abbrev counterSource := "bgb.316.1.undetermined-counterperformance"
abbrev thirdEquitySource := "bgb.317.1.1.third-equity-default"
abbrev unanimitySource := "bgb.317.2.1.unanimity-default"
abbrev averageSource := "bgb.317.2.1.average-default"
abbrev thirdDeliverySource := "bgb.318.1.1.to-either-party"
abbrev avoidGroundSource := "bgb.318.2.1.exclusive-parties-and-grounds"
abbrev oppositionSource := "bgb.318.2.1.opposing-party"
abbrev promptSource := "bgb.318.2.2.prompt-after-knowledge"
abbrev limitSource := "bgb.318.2.3.thirty-years-after-determination"
abbrev manifestSource := "bgb.319.1.1.manifestly-unfair-nonbinding"
abbrev thirdReplacementSource := "bgb.319.1.2.unfair-judicial-determination"
abbrev thirdLapseSource := "bgb.319.1.2.failure-judicial-determination"
abbrev freeLapseSource := "bgb.319.2.1.free-choice-contract-ineffective"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def named (source label name : String) : Guard :=
  if name.isEmpty then fact source label .unknown else fact source (label ++ " · " ++ name) .yes

/-- Die Auswertung betrifft die Bestimmung einer bestimmten Leistung im bezeichneten Vertrag. -/
structure Context where
  contract : String
  performance : String
  mandate : String
  left : String
  right : String
  concluded : Occurrence
  asOf : Tick
  legalBasis : Evidence := .unknown
  textApplicable : Evidence := .unknown
  ordinaryScope : Evidence := .unknown
  deriving Repr

def Context.isParty (context : Context) (actor : String) : Bool := actor == context.left || actor == context.right

def Context.otherOf (context : Context) (actor recipient : String) : Bool :=
  (actor == context.left && recipient == context.right) || (actor == context.right && recipient == context.left)

def Context.base (context : Context) (source : String) : Guard := .all [
  named source "Betroffener Vertrag" context.contract,
  named source "Betroffene Leistung" context.performance,
  named source "Bezeichnete Bestimmungszuweisung" context.mandate,
  named source "Erster Vertragsteil" context.left,
  named source "Zweiter Vertragsteil" context.right,
  .check "Die Vertragsparteien sind verschieden" (context.left != context.right),
  context.concluded.observed context.asOf "Vertrag ist geschlossen" [source],
  fact source "Andere Voraussetzungen der zugrunde liegenden vertraglichen Bindung stehen für den geprüften Umfang fest"
    context.legalBasis,
  fact source "Zeitliche Anwendbarkeit dieser BGB-Fassung ist als Fallprämisse geklärt" context.textApplicable,
  fact source "Geprüfter Bestimmungsbereich, einschließlich des Vorrangs besonderer Regelungen, ist geklärt"
    context.ordinaryScope]

inductive Authority where
  | party (holder : String) | thirdPersons (holders : List String) | unresolved | unknown | disputed
  deriving Repr

inductive Standard where
  | equitable | free | another | unresolved | unknown | disputed
  deriving Repr

def Standard.forEquity (standard : Standard) (remainingDoubt : Evidence) (source : String) : Guard :=
  match standard with
  | .equitable => fact source "Billiges Ermessen ausdrücklich für diese Bestimmung maßgeblich" .yes
  | .unresolved => fact source "Billiges Ermessen bleibt nach Auslegung als Zweifelsregel maßgeblich" remainingDoubt
  | .unknown => fact source "Maßstab und mögliche Anwendung der gesetzlichen Zweifelsregel" .unknown
  | .disputed => fact source "Maßstab und mögliche Anwendung der gesetzlichen Zweifelsregel" .disputed
  | .free | .another => fact source "Billiges Ermessen aufgrund der Vereinbarung oder Zweifelsregel maßgeblich" .no

def Standard.forFreeChoice (standard : Standard) : Guard := fact freeLapseSource
  "Bestimmung nach freiem Belieben ist rechtlich maßgeblich" (match standard with
    | .free => .yes | .unknown | .unresolved => .unknown | .disputed => .disputed | _ => .no)

structure Counterperformance where
  promised : Evidence := .unknown
  magnitudeUndetermined : Evidence := .unknown
  creditor : String := ""
  creditorOfExactlyThisCounterperformance : Evidence := .unknown
  unresolvedAfterInterpretation : Evidence := .unknown
  deriving Repr

def Counterperformance.presumption (counter : Counterperformance) (context : Context) (authority : Authority) : Guard := .all [
  context.base counterSource,
  fact counterSource "Die untersuchte Gegenleistung ist für eine Leistung versprochen" counter.promised,
  fact counterSource "Gerade der Umfang der versprochenen Gegenleistung ist unbestimmt" counter.magnitudeUndetermined,
  if counter.creditor.isEmpty then fact counterSource "Bezugspartei der Gegenleistungsforderung" .unknown
  else .check ("Forderungsberechtigter gehört zu diesem Vertrag · " ++ counter.creditor) (context.isParty counter.creditor),
  fact counterSource "Diese Partei kann genau die betreffende Gegenleistung fordern" counter.creditorOfExactlyThisCounterperformance,
  fact counterSource "Nach Auslegung bleibt der gesetzliche Zweifelsfall für die Bestimmungszuständigkeit"
    counter.unresolvedAfterInterpretation,
  fact counterSource "Keine vorrangig bestimmte Person für diese Leistungsbestimmung" (match authority with
    | .unresolved => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no)]

inductive Content where
  | terms (canonical : String) | sum (value : Int) (unit : String) | unknown | disputed
  deriving Repr, BEq

def Content.known (content : Content) (source : String) : Guard := match content with
  | .terms canonical => named source "Rechtlich vergleichbare Fassung der konkreten Bestimmung" canonical
  | .sum amount unit => named source (s!"Bestimmter Zahlenwert {amount} in festgelegter Maßeinheit") unit
  | .unknown => fact source "Inhalt der konkreten Bestimmung" .unknown
  | .disputed => fact source "Inhalt der konkreten Bestimmung" .disputed

def Content.amountIn (unit : String) : Content → Option Int
  | .sum amount actual => if actual == unit then some amount else none
  | _ => none

structure ExactAmount where
  numerator : Int
  denominator : Nat
  unit : String
  deriving Repr, DecidableEq

def ExactAmount.render (amount : ExactAmount) : String :=
  s!"{amount.numerator}/{amount.denominator} {amount.unit}"

/-- Gesetzliches arithmetisches Mittel für verschiedene Summen derselben Einheit.
    Die Eingabe besteht aus den getrennt gewonnenen Summen aller am Vertrag beteiligten Bestimmer. -/
def average (values : List Content) : Option ExactAmount :=
  match values with
  | (.sum first unit) :: next :: rest =>
    if unit.isEmpty || (next :: rest).all (· == .sum first unit) then none
    else ((next :: rest).mapM (Content.amountIn unit)).map fun sums =>
      ⟨sums.foldl (· + ·) first, rest.length + 2, unit⟩
  | _ => none

theorem average_needs_multiple (contents : List Content) (amount : ExactAmount)
    (computed : average contents = some amount) : 2 ≤ amount.denominator := by
  cases contents with
  | nil => simp [average] at computed
  | cons first tail =>
    cases tail with
    | nil => cases first <;> simp [average] at computed
    | cons next rest =>
      cases first with
      | sum value unit =>
        change (if unit.isEmpty || (next :: rest).all (· == .sum value unit) then none
          else ((next :: rest).mapM (Content.amountIn unit)).map fun sums =>
            ⟨sums.foldl (· + ·) value, rest.length + 2, unit⟩) = some amount at computed
        split at computed
        · contradiction
        · cases evaluated : (next :: rest).mapM (Content.amountIn unit) with
          | none => simp [evaluated] at computed
          | some amounts =>
            simp only [evaluated, Option.map, Option.some.injEq] at computed
            cases computed
            change 2 ≤ rest.length + 2
            exact Nat.le_add_left 2 rest.length
      | terms canonical => simp [average] at computed
      | unknown => simp [average] at computed
      | disputed => simp [average] at computed

def unanimous (values : List Content) : Bool := match values with
  | [] => false
  | value :: tail => tail.all (· == value)

structure Decision where
  id : String
  contract : String
  mandate : String
  performance : String
  actor : String
  recipient : String
  content : Content
  made : Occurrence
  declared : Occurrence
  received : Occurrence
  otherwiseEffective : Evidence := .unknown
  deriving Repr

def Decision.inMandate (decision : Decision) (context : Context) : Bool :=
  decision.contract == context.contract && decision.mandate == context.mandate && decision.performance == context.performance

def Decision.delivered (decision : Decision) (context : Context) (time : Tick) (source : String) : Guard := .all [
  named source "Bestimmung ist individuell bezeichnet" decision.id,
  .check "Erklärung bezieht sich genau auf den Vertrag, die Bestimmungszuweisung und die Leistung" (decision.inMandate context),
  decision.content.known source,
  decision.made.observed time "Bestimmung getroffen" [source],
  decision.declared.observed time "Bestimmung durch konkrete Erklärung abgegeben" [source],
  decision.received.observed time "Die Erklärung ist ihrem bezeichneten Empfänger rechtlich zugegangen" [source],
  .check "Bestimmung seit Vertragsschluss und in gesicherter Reihenfolge getroffen, erklärt und zugegangen"
    (context.concluded.atTime ≤ decision.made.atTime && decision.made.atTime ≤ decision.declared.atTime &&
      decision.declared.atTime ≤ decision.received.atTime),
  fact source "Weitere Wirksamkeitsvoraussetzungen für genau diese Erklärung und Bestimmungsbefugnis sind geklärt"
    decision.otherwiseEffective]

def Decision.byParty (decision : Decision) (context : Context) (holder : String) : Guard := .all [
  .check "Bestimmung stammt von der zuständigen Vertragspartei" (decision.actor == holder),
  .check "Erklärung der bestimmenden Partei an den anderen Vertragsteil" (context.otherOf holder decision.recipient),
  decision.delivered context context.asOf partyDeliverySource]

def Decision.byThird (decision : Decision) (context : Context) (holder : String) : Guard := .all [
  .check "Bestimmung stammt von dem dafür eingesetzten Dritten" (decision.actor == holder && !context.isParty holder),
  .check "Die Bestimmungserklärung des Dritten ist einem der Vertragschließenden zugegangen" (context.isParty decision.recipient),
  decision.delivered context context.asOf thirdDeliverySource]

structure ThirdRecords where
  decisions : List Decision := []
  closed : Evidence := .unknown
  deriving Repr

def ThirdRecords.options (records : ThirdRecords) (context : Context) (actor : String) : List Decision :=
  records.decisions.filter fun decision => decision.inMandate context && decision.actor == actor

def ThirdRecords.possible (records : ThirdRecords) (context : Context) (actor : String) : List Decision :=
  (records.options context actor).filter (fun decision => !(decision.byThird context actor).established false)

def ThirdRecords.declaration (records : ThirdRecords) (context : Context) (actor : String) : Guard :=
  let other := fact thirdDeliverySource ("Anderweitige maßgebliche Erklärung des Dritten im geprüften Bestand · " ++ actor)
    (absentEvidence records.closed)
  match records.possible context actor with
  | [decision] => .any [decision.byThird context actor, other]
  | [] => .any [other, .any ((records.options context actor).map (·.byThird context actor))]
  | candidates =>
    let supported := candidates.filter fun decision => (decision.byThird context actor).established
    fact thirdDeliverySource ("Mehrere unaufgelöste Bestimmungsangaben zu demselben Dritten · " ++ actor)
      (if 1 < supported.length then .disputed else .unknown)

def ThirdRecords.unique (records : ThirdRecords) (context : Context) (actors : List String) : Option (List Decision) :=
  actors.mapM fun actor => match records.possible context actor with
    | [decision] => if (decision.byThird context actor).established then some decision else none
    | _ => none

inductive Equity where
  | fair | unfair | manifestlyUnfair | unknown | disputed
  deriving Repr

def Equity.within (assessment : Equity) (source : String) (manifestOnly : Bool) : Guard :=
  fact source (if manifestOnly then "Bestimmung ist offenbar unbillig" else "Bestimmung entspricht der Billigkeit")
    (match assessment with
      | .fair => if manifestOnly then .no else .yes
      | .unfair => .no
      | .manifestlyUnfair => if manifestOnly then .yes else .no
      | .unknown => .unknown
      | .disputed => .disputed)

inductive Impediment where
  | unable | unwilling | delayed
  deriving Repr, BEq

def Impediment.describe : Impediment → String
  | .unable => "Bestimmung ist dem Zuständigen nicht möglich"
  | .unwilling => "Zuständiger will die Bestimmung nicht treffen"
  | .delayed => "Rechtlich festgestellte Verzögerung der Bestimmung"

def Impediment.id : Impediment → String
  | .unable => "inability" | .unwilling => "unwillingness" | .delayed => "delay"

def Impediment.all : List Impediment := [.unable, .unwilling, .delayed]

structure Obstacle where
  event : Occurrence
  contract : String
  mandate : String
  performance : String
  actor : String
  modeOfFailure : Impediment
  stillOperative : Evidence := .unknown
  deriving Repr

def Obstacle.applies (obstacle : Obstacle) (context : Context) (authorized : List String)
    (kind : Impediment) (source : String) : Guard := .all [
  .check "Hindernis ist dieser Bestimmungspflicht und dieser Leistung zugeordnet"
    (obstacle.contract == context.contract && obstacle.performance == context.performance && obstacle.mandate == context.mandate),
  .check ("Das Hindernis betrifft eine für diese Bestimmung zuständige Person · " ++ obstacle.actor)
    (authorized.contains obstacle.actor),
  .check "Konkrete gesetzliche Hindernisalternative liegt vor" (obstacle.modeOfFailure == kind),
  obstacle.event.observed context.asOf kind.describe [source],
  .check "Hindernis liegt bei oder nach Begründung der Bestimmungspflicht"
    (context.concluded.atTime ≤ obstacle.event.atTime),
  fact source "Hindernis oder Verzögerung wirkt für gerade diese Bestimmungspflicht am Bewertungszeitpunkt fort" obstacle.stillOperative]

inductive ChallengeReason where
  | mistake | threat | fraud | another | unknown | disputed
  deriving Repr

def ChallengeReason.qualifies (reason : ChallengeReason) : Guard := fact avoidGroundSource
  (match reason with
    | .mistake => "Irrtum ist der Anfechtungsgrund" | .threat => "Drohung ist der Anfechtungsgrund"
    | .fraud => "Arglistige Täuschung ist der Anfechtungsgrund" | _ => "Anfechtungsgrund nach § 318 Abs. 2 liegt vor")
  (match reason with
    | .mistake | .threat | .fraud => .yes | .another => .no | .unknown => .unknown | .disputed => .disputed)

inductive CollectiveAnchor where
  | lastIndividualTaking | lastEffectiveReceipt | unknown | disputed
  deriving Repr

def CollectiveAnchor.timing (anchor : CollectiveAnchor) (decisions : List Decision) (takenAt : Tick) : Guard :=
  match anchor with
  | .lastIndividualTaking => .check "Im gewählten Modell ist das letzte belegte Treffen einer Einzelbestimmung der Kollektivanker"
    (takenAt == decisions.foldl (fun last decision => max last decision.made.atTime) 0)
  | .lastEffectiveReceipt => .check "Im gewählten Modell ist der letzte belegte rechtserhebliche Zugang der Kollektivanker"
    (takenAt == decisions.foldl (fun last decision => max last decision.received.atTime) 0)
  | .unknown => fact limitSource "Anknüpfungsmaßstab des Kollektivvorgangs ist rechtlich festgestellt" .unknown
  | .disputed => fact limitSource "Anknüpfungsmaßstab des Kollektivvorgangs ist rechtlich festgestellt" .disputed

structure Challenge where
  target : String
  actor : String
  opponent : String
  reason : ChallengeReason := .unknown
  reasonEstablishedHere : Evidence := .unknown
  knowledge : Record Occurrence := {}
  declared : Occurrence
  received : Occurrence
  otherwiseEffective : Evidence := .unknown
  legallyPrompt : Evidence := .unknown
  takenAt : Occurrence
  tiedToCompletedDetermination : Evidence := .unknown
  absoluteCutoff : LastAllowed := {}
  calculatedFromTakingAt : Option Tick := none
  collectiveAnchor : CollectiveAnchor := .unknown
  sameTickKnowledgeFirst : Evidence := .unknown
  deriving Repr

def Challenge.eligible (challenge : Challenge) (context : Context) (target : String) : Guard := .all [
  named avoidGroundSource "Anfechtungsgegenstand: getroffene Drittbestimmung" target,
  .check "Anfechtung bezieht sich auf genau die bezeichnete Drittbestimmung" (challenge.target == target),
  .check "Anfechtender ist einer der Vertragschließenden" (context.isParty challenge.actor),
  challenge.reason.qualifies,
  fact avoidGroundSource "Anfechtungsgrund erfasst materiell gerade diese Bestimmung" challenge.reasonEstablishedHere]

def Challenge.addressed (challenge : Challenge) (context : Context) : Guard := .all [
  .check "Anfechtungsgegner ist gerade der andere Vertragschließende" (context.otherOf challenge.actor challenge.opponent),
  challenge.declared.observed context.asOf "Konkrete Anfechtungserklärung abgegeben" [oppositionSource],
  challenge.received.observed context.asOf "Konkrete Anfechtungserklärung dem Gegner rechtlich zugegangen" [oppositionSource],
  .check "Reihenfolge: Bestimmung getroffen, Anfechtung erklärt und zugegangen"
    (challenge.takenAt.atTime ≤ challenge.declared.atTime && challenge.declared.atTime ≤ challenge.received.atTime),
  fact oppositionSource "Andere Wirksamkeitsvoraussetzungen dieser Anfechtungserklärung sind festgestellt" challenge.otherwiseEffective]

def Challenge.prompt (challenge : Challenge) (context : Context) : Guard := .all [
  challenge.knowledge.guard "Kenntnis dieser Partei von ihrem konkreten Anfechtungsgrund" [promptSource] fun knowledge => .all [
    knowledge.observed context.asOf "Anfechtender hat Kenntnis vom maßgeblichen Grund erlangt" [promptSource],
    .check "Die Kenntnis liegt spätestens bei der Erklärung der Anfechtung" (knowledge.atTime ≤ challenge.declared.atTime),
    if knowledge.atTime == challenge.declared.atTime then
      fact promptSource "Bei gleicher Zeitmarke ist Kenntnis vor der Erklärung gesondert festgestellt" challenge.sameTickKnowledgeFirst
    else .top],
  fact promptSource "Genau diese Anfechtung erfolgte rechtlich unverzüglich nach Kenntniserlangung" challenge.legallyPrompt]

def Challenge.absolutePeriod (challenge : Challenge) (context : Context) (within : Bool) : Guard := .all [
  challenge.takenAt.observed context.asOf "Getroffene Bestimmung, an die die absolute Grenze anknüpft" [limitSource],
  fact limitSource "Angegebene Zeit der Bestimmung gehört zur konkret angefochtenen Drittbestimmung" challenge.tiedToCompletedDetermination,
  fact limitSource "Letzte zulässige Zeitmarke der absoluten 30-Jahre-Frist ist nach den anwendbaren Kalenderregeln rechtlich bestimmt"
    challenge.absoluteCutoff.legallyDetermined,
  match challenge.calculatedFromTakingAt, challenge.absoluteCutoff.last with
  | some start, some cutoff => .all [
    .check "Berechnung knüpft an das Treffen der Bestimmung an" (start == challenge.takenAt.atTime && start ≤ cutoff),
    if within then .check s!"Zugang t={challenge.received.atTime} liegt bis zur rechtlichen Ausschlussgrenze t={cutoff}"
      (challenge.received.atTime ≤ cutoff)
    else .check s!"Zugang t={challenge.received.atTime} liegt nach der rechtlichen Ausschlussgrenze t={cutoff}"
      (cutoff < challenge.received.atTime)]
  | _, _ => fact limitSource "Ausgangspunkt und Ende der absoluten 30-Jahre-Frist" .unknown]

structure Facts where
  context : Context
  authority : Authority := .unknown
  assignmentEffectiveHere : Evidence := .unknown
  standard : Standard := .unknown
  modeDoubt : Evidence := .unknown
  counterperformance : Counterperformance := {}
  decision : Record Decision := {}
  thirds : ThirdRecords := {}
  concurrenceDoubt : Evidence := .unknown
  sumDoubt : Evidence := .unknown
  settledTarget : String := ""
  partyEquity : Equity := .unknown
  thirdEquity : Equity := .unknown
  impediments : List Obstacle := []
  obstaclesClosed : Evidence := .unknown
  challenge : Record Challenge := {}
  deriving Repr

def Facts.party (facts : Facts) : String := match facts.authority with
  | .party holder => holder
  | _ => facts.counterperformance.creditor

def Facts.authorizedParty (facts : Facts) : Guard := .any [
  .all [facts.context.base partyEquitySource,
    fact partyEquitySource "Wirksame Zuweisung gerade dieser Bestimmung" facts.assignmentEffectiveHere,
    match facts.authority with
    | .party actor => .check "Die zur Bestimmung berufene Person ist Vertragspartei" (facts.context.isParty actor)
    | .unknown => fact partyEquitySource "Zuweisung an einen der Vertragschließenden" .unknown
    | .disputed => fact partyEquitySource "Zuweisung an einen der Vertragschließenden" .disputed
    | _ => fact partyEquitySource "Zuweisung an einen der Vertragschließenden" .no],
  facts.counterperformance.presumption facts.context facts.authority]

def Facts.partyStandard (facts : Facts) : Guard := .all [facts.authorizedParty,
  facts.standard.forEquity facts.modeDoubt partyEquitySource]

def Facts.partyDecision (facts : Facts) : Guard := .all [facts.authorizedParty,
  facts.decision.guard "Bestimmungserklärung des zuständigen Vertragsteils" [partyDeliverySource]
    (·.byParty facts.context facts.party)]

def Facts.partyBinding (facts : Facts) : Guard := .all [facts.partyStandard, facts.partyDecision,
  facts.partyEquity.within partyBindingSource false]

def Facts.partyUnfair (facts : Facts) : Guard := .all [facts.partyStandard, facts.partyDecision,
  .deny (facts.partyEquity.within partyJudgmentSource false)]

def Facts.obstacle (facts : Facts) (authorized : List String) (kind : Impediment) (source : String) : Guard := .any [
  .any ((facts.impediments.filter (·.modeOfFailure == kind)).map (·.applies facts.context authorized kind source)),
  fact source ("Weitere Feststellung im geprüften Umfang · " ++ kind.describe) (absentEvidence facts.obstaclesClosed)]

def Facts.appointed (facts : Facts) : List String := match facts.authority with
  | .thirdPersons actors => actors | _ => []

def Facts.numberAppointed (facts : Facts) (predicate : Nat → Bool) (source label : String) : Guard :=
  match facts.authority with
  | .thirdPersons actors => .check label (predicate actors.length)
  | .unknown => fact source label .unknown
  | .disputed => fact source label .disputed
  | _ => fact source label .no

def Facts.authorizedThirds (facts : Facts) : Guard := .all [
  facts.context.base thirdEquitySource,
  fact thirdEquitySource "Wirksame Überlassung genau dieser Leistungsbestimmung durch die Vertragsparteien" facts.assignmentEffectiveHere,
  match facts.authority with
  | .thirdPersons actors => .all [
    .check "Wenigstens ein eindeutig bestimmter Dritter" (!actors.isEmpty),
    .check "Alle berufenen Dritten sind verschiedene Personen außerhalb der Vertragsparteien"
      (actors.all (fun actor => !actor.isEmpty && !facts.context.isParty actor) && actors.eraseDups.length == actors.length)]
  | .unknown => fact thirdEquitySource "Überlassung an einen Dritten belegt" .unknown
  | .disputed => fact thirdEquitySource "Überlassung an einen Dritten belegt" .disputed
  | _ => fact thirdEquitySource "Überlassung an einen Dritten belegt" .no]

def Facts.thirdStandard (facts : Facts) : Guard := .all [facts.authorizedThirds,
  facts.standard.forEquity facts.modeDoubt thirdEquitySource]

def Facts.thirdDeclarations (facts : Facts) : Guard :=
  .all [facts.authorizedThirds, .all (facts.appointed.map (facts.thirds.declaration facts.context))]

def Facts.thirdDeliveredAtLeastOne (facts : Facts) : Guard :=
  .all [facts.authorizedThirds, match facts.authority with
    | .thirdPersons actors => .any (actors.map (facts.thirds.declaration facts.context))
    | .unknown => fact thirdDeliverySource "Zugegangene Erklärung eines beauftragten Dritten" .unknown
    | .disputed => fact thirdDeliverySource "Zugegangene Erklärung eines beauftragten Dritten" .disputed
    | _ => .bottom]

def Facts.thirdSingle (facts : Facts) : Guard := .all [facts.thirdDeclarations,
  facts.numberAppointed (· == 1) thirdEquitySource "Genau ein Dritter ist zur Bestimmung berufen"]

def Facts.pluralThirds (facts : Facts) : Guard := .all [facts.authorizedThirds,
  facts.numberAppointed (fun count => 1 < count) unanimitySource "Mehr als ein Dritter ist zu dieser Bestimmung berufen"]

def Facts.jointDoubt (facts : Facts) : Guard := .all [facts.pluralThirds,
  fact unanimitySource "Nach Auslegung ist keine abweichende Entscheidungsregel für mehrere Dritte bestimmt"
    facts.concurrenceDoubt]

def Facts.values (facts : Facts) : Option (List Content) :=
  (facts.thirds.unique facts.context facts.appointed).map (List.map Decision.content)

def Facts.agreement (facts : Facts) : Guard := .all [facts.jointDoubt, facts.thirdDeclarations,
  match facts.values with
  | none => fact unanimitySource "Alle berufen und einzeln wirksam erklärten Inhalte sind auswertbar" .unknown
  | some values => .check "Alle berufenen Dritten haben dieselbe rechtlich vergleichbare Bestimmung vorgenommen"
    (unanimous values)]

def Facts.mean (facts : Facts) : Option ExactAmount := facts.values.bind average

def Facts.sumDecision (facts : Facts) : Guard := .all [facts.pluralThirds, facts.thirdDeclarations,
  fact averageSource "Für die Bestimmung verschiedener Summen bleibt nach Auslegung die Zweifelsregel maßgeblich" facts.sumDoubt,
  match facts.values with
  | none => fact averageSource "Wirksam erklärte, gleichartige Summen aller berufenen Dritten sind auswertbar" .unknown
  | some values => .check "Berufene Dritte haben verschiedene Summen mit derselben Maßeinheit bestimmt"
    (average values).isSome]

def Facts.thirdDecision (facts : Facts) : Guard := .any [facts.thirdSingle, facts.agreement, facts.sumDecision]

def Facts.manifestlyUnfair (facts : Facts) : Guard := .all [facts.thirdStandard, facts.thirdDecision,
  facts.thirdEquity.within manifestSource true]

def Facts.thirdFailure (facts : Facts) (kind : Impediment) (freeChoice : Bool) : Guard :=
  let source := if freeChoice then freeLapseSource else thirdLapseSource
  .all [if freeChoice then .all [facts.authorizedThirds, facts.standard.forFreeChoice] else facts.thirdStandard,
    facts.obstacle facts.appointed kind source]

def Facts.challengeTimeline (facts : Facts) (challenge : Challenge) : Guard := .all [
  challenge.takenAt.observed facts.context.asOf "Getroffene Drittbestimmung als Anfechtungsgegenstand" [limitSource],
  fact limitSource "Angegebene Zeit der Bestimmung gehört zur konkret angefochtenen Drittbestimmung"
    challenge.tiedToCompletedDetermination,
  match facts.thirds.unique facts.context facts.appointed with
  | none => fact avoidGroundSource "Zeitliche Zuordnung aller maßgeblichen Drittbestimmungen" .unknown
  | some [] => .bottom
  | some [decision] => .all [
    .check "Anfechtungsgegenstand ist die konkret ermittelte Bestimmung des einzelnen Dritten"
      (facts.settledTarget == decision.id),
    .check "Ausgangspunkt der Ausschlussfrist stimmt mit dem Zeitpunkt dieser Bestimmung überein"
      (challenge.takenAt.atTime == decision.made.atTime),
    .check "Bestimmung des Dritten ist spätestens bei Abgabe der Anfechtung zugegangen"
      (decision.received.atTime ≤ challenge.declared.atTime)]
  | some decisions => .all [challenge.collectiveAnchor.timing decisions challenge.takenAt.atTime,
    .check "Alle Teilbestimmungen sind spätestens bei der angefochtenen Gesamtbestimmung getroffen und bis zur Anfechtung wirksam erklärt"
      (decisions.all fun decision => decision.made.atTime ≤ challenge.takenAt.atTime &&
        decision.received.atTime ≤ challenge.declared.atTime)]]

def Facts.considerChallenge (facts : Facts) (extra : Challenge → Guard) : Guard := .all [facts.thirdDecision,
  facts.challenge.guard "Auf die getroffene Drittbestimmung bezogene Anfechtungserklärung" [avoidGroundSource] fun challenge =>
    .all [challenge.eligible facts.context facts.settledTarget, facts.challengeTimeline challenge, extra challenge]]

def Facts.challengeEffective (facts : Facts) : Guard := facts.considerChallenge fun challenge => .all [
  challenge.addressed facts.context, challenge.prompt facts.context, challenge.absolutePeriod facts.context true]

def Facts.challengeExcluded (facts : Facts) : Guard := facts.considerChallenge fun challenge => .all [
  challenge.addressed facts.context, challenge.absolutePeriod facts.context false]

inductive Effect where
  | legalStandard (third : Bool) | designatedCounterparty (creditor : String)
  | declaration (third : Bool) | consensusRequired | consensus | mean (value : Option ExactAmount)
  | partyBinding | partyNonbinding | thirdNonbinding | byJudgment (because : String) | contractIneffective (why : Impediment)
  | challengeCompetence | challengeOpponent | challengePrompt | challengeEffective | challengeExcluded
  deriving Repr

def Effect.render : Effect → String
  | .legalStandard false => "Bestimmender Vertragsteil hat nach billigem Ermessen zu entscheiden."
  | .legalStandard true => "Bestimmender Dritter hat nach billigem Ermessen zu entscheiden."
  | .designatedCounterparty creditor => "Bestimmungsrecht für den unbestimmten Gegenleistungsumfang steht im Zweifel zu: " ++ creditor
  | .declaration false => "Bestimmung des zuständigen Teils gegenüber dem anderen Vertragschließenden erklärt."
  | .declaration true => "Bestimmungserklärung eines berufenen Dritten gegenüber einem der Vertragschließenden ist belegt."
  | .consensusRequired => "Bei mehreren Dritten ist im Zweifel allseitige Übereinstimmung erforderlich. Für verschiedene Summen gilt die besondere Zweifelsregel."
  | .consensus => "Alle berufenen Dritten haben übereinstimmende Inhalte wirksam erklärt."
  | .mean (some amount) => "Vollständige Summenbestimmung im Zweifel durch den arithmetischen Mittelwert " ++ amount.render
  | .mean none => "Arithmetischer Mittelwert für die Summe bleibt zu bestimmen."
  | .partyBinding => "Bestimmung des Vertragsteils ist für den anderen Teil nach Maßgabe der Billigkeit verbindlich."
  | .partyNonbinding => "Bestimmung des Vertragsteils entspricht der Billigkeit nicht und ist insoweit unverbindlich."
  | .thirdNonbinding => "Offenbar unbillige Drittbestimmung ist für die Vertragschließenden unverbindlich."
  | .byJudgment because => "Die Bestimmung ist durch Urteil zu treffen. " ++ because
  | .contractIneffective why => "Vertrag ist im geprüften Umfang wegen ausfallender oder verzögerter Bestimmung nach freiem Belieben unwirksam. " ++ why.describe
  | .challengeCompetence => "Berechtigter Vertragschließender und zulässiger Anfechtungsgrund für die getroffene Drittbestimmung festgestellt."
  | .challengeOpponent => "Die Anfechtung richtet sich gegen den anderen Vertragschließenden."
  | .challengePrompt => "Anfechtungsfrist der Unverzüglichkeit seit Kenntnis ist für diese Erklärung gewahrt."
  | .challengeEffective => "Anfechtung der bezeichneten Drittbestimmung erfüllt die geprüften Voraussetzungen des § 318 Abs. 2."
  | .challengeExcluded => "Anfechtung ist wegen der verstrichenen absoluten 30-Jahre-Frist ausgeschlossen."

def Facts.branch (facts : Facts) (id : String) (sources : List String) (effect : Effect) (path : Guard)
    (atTime : Option Tick := none) : Branch Effect := ⟨id, sources, facts.context.performance, effect, path, atTime⟩

def Facts.partyRules (facts : Facts) : List (Branch Effect) :=
  [facts.branch "counterperformance-authority" [counterSource] (.designatedCounterparty facts.counterperformance.creditor)
    (facts.counterperformance.presumption facts.context facts.authority),
   facts.branch "party-equitable-standard" [partyEquitySource] (.legalStandard false) facts.partyStandard,
   facts.branch "party-declaration" [partyDeliverySource] (.declaration false) facts.partyDecision,
   facts.branch "party-binding" [partyBindingSource] .partyBinding facts.partyBinding,
   facts.branch "party-nonbinding" [partyBindingSource, partyJudgmentSource] .partyNonbinding facts.partyUnfair,
   facts.branch "party-judgment-unfair" [partyJudgmentSource] (.byJudgment "Parteibestimmung ist unbillig.") facts.partyUnfair,
   facts.branch "party-judgment-delay" [partyDelaySource] (.byJudgment "Parteibestimmung verzögert sich rechtlich erheblich.")
     (.all [facts.partyStandard, facts.obstacle [facts.party] .delayed partyDelaySource])]

def Facts.thirdRules (facts : Facts) : List (Branch Effect) :=
  [facts.branch "third-equitable-standard" [thirdEquitySource] (.legalStandard true) facts.thirdStandard,
   facts.branch "third-declaration" [thirdDeliverySource] (.declaration true) facts.thirdDeliveredAtLeastOne,
   facts.branch "all-third-consensus-required" [unanimitySource] .consensusRequired facts.jointDoubt,
   facts.branch "all-third-consensus" [unanimitySource, thirdDeliverySource] .consensus facts.agreement,
   facts.branch "third-sum-mean" [averageSource, thirdDeliverySource]
     (.mean (if facts.sumDecision.established then facts.mean else none)) facts.sumDecision,
   facts.branch "third-nonbinding" [manifestSource] .thirdNonbinding facts.manifestlyUnfair,
   facts.branch "third-judgment-unfair" [thirdReplacementSource] (.byJudgment "Drittbestimmung ist offenbar unbillig.")
     facts.manifestlyUnfair] ++
  (Impediment.all.flatMap fun kind =>
    [facts.branch ("third-judgment-" ++ kind.id) [thirdLapseSource] (.byJudgment kind.describe)
      (facts.thirdFailure kind false),
     facts.branch ("free-choice-invalid-" ++ kind.id) [freeLapseSource] (.contractIneffective kind)
      (facts.thirdFailure kind true)])

def Facts.challengeRules (facts : Facts) : List (Branch Effect) :=
  let access := facts.challenge.selected.map (·.received.atTime)
  [facts.branch "challenge-competence" [avoidGroundSource] .challengeCompetence
    (facts.considerChallenge (fun _ => .top)),
   facts.branch "challenge-opponent" [oppositionSource] .challengeOpponent
    (facts.considerChallenge (·.addressed facts.context)) access,
   facts.branch "challenge-prompt" [promptSource] .challengePrompt
    (facts.considerChallenge (·.prompt facts.context)) access,
   facts.branch "challenge-effective" [avoidGroundSource, oppositionSource, promptSource, limitSource] .challengeEffective
    facts.challengeEffective access,
   facts.branch "challenge-excluded" [limitSource] .challengeExcluded facts.challengeExcluded access]

def Facts.rules (facts : Facts) : List (Branch Effect) := facts.partyRules ++ facts.thirdRules ++ facts.challengeRules

def Facts.finding (facts : Facts) (id : String) (sign : Bool := true) : Bool :=
  facts.rules.any fun branch => branch.id == id && branch.guard.established sign

def Facts.openFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun branch => branch.id == id && !branch.supported && !branch.guard.established false

end GermanLegalLean.BGB.PerformanceDetermination

namespace GermanLegalLean.BGB.PerformanceDetermination

namespace Examples

open GermanLegalLean.BGB.PerformanceBreach (Occurrence Record)

def seen (label : String) (time : Tick) : Occurrence := ⟨label, time, .yes⟩
def recorded (value : α) : Record α := ⟨some value, .yes⟩
def absent : Record α := { closed := .yes }

def context : Context :=
  ⟨"Vertrag V", "Leistung L", "Zuweisung Z", "A", "B", seen "Vertragsschluss" 8, 24, .yes, .yes, .yes⟩

def determination (actor recipient : String) (value : Content) : Decision := {
  id := "Bestimmung " ++ actor, contract := "Vertrag V", mandate := "Zuweisung Z", performance := "Leistung L",
  actor, recipient, content := value,
  made := seen "Bestimmung getroffen" 11, declared := seen "Bestimmungserklärung abgegeben" 12,
  received := seen "Bestimmungserklärung zugegangen" 14, otherwiseEffective := .yes }

def partyDecision : Decision := determination "A" "B" (.terms "Beschreibung W")

def party : Facts := {
  context, authority := .party "A", assignmentEffectiveHere := .yes,
  standard := .unresolved, modeDoubt := .yes, decision := recorded partyDecision, partyEquity := .fair,
  obstaclesClosed := .yes, challenge := absent, thirds := ⟨[], .yes⟩ }

def price : Counterperformance := ⟨.yes, .yes, "A", .yes, .yes⟩
def priceCase : Facts := { party with authority := .unresolved, counterperformance := price }

def obstacle (kind : Impediment) (actor : String := "X") : Obstacle :=
  ⟨seen kind.describe 15, "Vertrag V", "Zuweisung Z", "Leistung L", actor, kind, .yes⟩

def partyDelayed : Facts := { party with decision := absent, impediments := [obstacle .delayed "A"] }

def thirdX : Decision := determination "X" "A" (.terms "Beschreibung W")
def thirdY : Decision := determination "Y" "B" (.terms "Beschreibung W")

def single : Facts := {
  context, authority := .thirdPersons ["X"], assignmentEffectiveHere := .yes,
  standard := .unresolved, modeDoubt := .yes, decision := absent, thirds := ⟨[thirdX], .yes⟩,
  concurrenceDoubt := .yes, sumDoubt := .yes, settledTarget := thirdX.id, thirdEquity := .fair,
  obstaclesClosed := .yes, challenge := absent }

def several : Facts := { single with authority := .thirdPersons ["X", "Y"], thirds := ⟨[thirdX, thirdY], .yes⟩ }

def outsiderAfterDecision : Decision := { thirdX with
  id := "Weiterer Versuch von X", recipient := "Z", declared := seen "Weiterer Versuch erklärt" 23,
  received := seen "Weiterer Versuch an unbeteiligte Person" 24 }

def withInvalidRetry (time : Tick) : Facts := { several with
  context := { context with asOf := time }, thirds := ⟨[thirdX, thirdY, outsiderAfterDecision], .yes⟩ }

def sums : Facts := { several with
  authority := .thirdPersons ["X", "Y", "Z"],
  thirds := ⟨[determination "X" "A" (.sum 100 "Cent"), determination "Y" "B" (.sum (-20) "Cent"),
    determination "Z" "A" (.sum 300 "Cent")], .yes⟩ }

def obstruction (kind : Impediment) (standard : Standard := .equitable) : Facts := { single with
  standard, thirds := ⟨[], .yes⟩, impediments := [obstacle kind] }

def challenge : Challenge := {
  target := thirdX.id, actor := "A", opponent := "B", reason := .mistake, reasonEstablishedHere := .yes,
  knowledge := recorded (seen "Kenntnis gerade dieses Anfechtungsgrundes" 16),
  declared := seen "Anfechtungserklärung abgegeben" 18, received := seen "Anfechtungserklärung zugegangen" 20,
  otherwiseEffective := .yes, legallyPrompt := .yes, takenAt := thirdX.made, tiedToCompletedDetermination := .yes,
  absoluteCutoff := ⟨some 30, .yes⟩, calculatedFromTakingAt := some 11 }

def challengeCase (value : Challenge := challenge) (time : Tick := 35) : Facts := { single with
  context := { context with asOf := time }, challenge := recorded value }

def collectiveChallenge (anchor : CollectiveAnchor) (time : Tick) : Facts := { sums with
  context := { context with asOf := 35 }, settledTarget := "Gesamtbestimmung G",
  challenge := recorded { challenge with
    target := "Gesamtbestimmung G", takenAt := seen "Bezeichneter Zeitpunkt der Gesamtbestimmung" time,
    calculatedFromTakingAt := some time, collectiveAnchor := anchor } }

end Examples

open Examples

theorem party_default_and_recipient :
    party.finding "party-equitable-standard" = true ∧
    ({party with standard := .free} : Facts).finding "party-equitable-standard" false = true ∧
    ({party with modeDoubt := .unknown} : Facts).openFinding "party-equitable-standard" = true ∧
    party.finding "party-declaration" = true ∧
    Facts.finding {party with decision := recorded { partyDecision with recipient := "A" }}
      "party-declaration" false = true ∧
    Facts.finding {party with decision := recorded { partyDecision with actor := "B" }}
      "party-declaration" false = true := by decide

theorem party_binding_or_judicial_determination :
    party.finding "party-binding" = true ∧
    ({party with partyEquity := .unfair} : Facts).finding "party-judgment-unfair" = true ∧
    ({party with partyEquity := .unfair} : Facts).finding "party-binding" false = true ∧
    ({party with partyEquity := .unknown} : Facts).openFinding "party-binding" = true ∧
    partyDelayed.finding "party-judgment-delay" = true ∧
    ({partyDelayed with impediments := [obstacle .unable "A"]} : Facts).finding "party-judgment-delay" false = true ∧
    ({partyDelayed with impediments := [obstacle .delayed "B"]} : Facts).finding "party-judgment-delay" false = true := by decide

theorem promised_counterperformance_is_necessary :
    priceCase.finding "counterperformance-authority" = true ∧
    priceCase.finding "party-declaration" = true ∧
    ({priceCase with counterperformance := { price with promised := .no }} : Facts).finding "counterperformance-authority" false = true ∧
    ({priceCase with counterperformance := { price with magnitudeUndetermined := .no }} : Facts).finding "counterperformance-authority" false = true ∧
    Facts.openFinding {priceCase with counterperformance := { price with creditorOfExactlyThisCounterperformance := .unknown }}
      "counterperformance-authority" = true ∧
    ({priceCase with authority := .party "B"} : Facts).finding "counterperformance-authority" false = true := by decide

theorem third_recipient_and_all_agreement :
    several.finding "all-third-consensus" = true ∧
    single.finding "third-equitable-standard" = true ∧
    ({single with thirds := ⟨[{thirdX with recipient := "B"}], .yes⟩} : Facts).finding "third-declaration" = true ∧
    ({single with thirds := ⟨[{thirdX with recipient := "Z"}], .yes⟩} : Facts).finding "third-declaration" false = true ∧
    ({single with thirds := ⟨[{thirdX with recipient := "Z"}], .unknown⟩} : Facts).openFinding "third-declaration" = true ∧
    Facts.finding {several with thirds := ⟨[thirdX, {thirdY with content := .terms "Anderer Inhalt"}], .yes⟩}
      "all-third-consensus" false = true ∧
    ({several with thirds := ⟨[thirdX], .unknown⟩} : Facts).openFinding "all-third-consensus" = true ∧
    Facts.openFinding {several with thirds := ⟨[thirdX, {thirdY with recipient := "Z", content := .terms "Anderer Inhalt"}], .unknown⟩}
      "all-third-consensus" = true ∧
    (withInvalidRetry 20).finding "all-third-consensus" = true ∧
    (withInvalidRetry 25).finding "all-third-consensus" = true ∧
    ({several with concurrenceDoubt := .no} : Facts).finding "all-third-consensus-required" false = true := by decide

theorem complete_average_is_exact :
    sums.mean = some ⟨380, 3, "Cent"⟩ ∧ sums.finding "third-sum-mean" = true ∧
    ({sums with sumDoubt := .unknown} : Facts).openFinding "third-sum-mean" = true ∧
    ({sums with concurrenceDoubt := .no} : Facts).finding "third-sum-mean" = true ∧
    ({sums with thirds := ⟨sums.thirds.decisions.take 2, .yes⟩} : Facts).finding "third-sum-mean" false = true ∧
    Facts.openFinding {sums with thirds := ⟨determination "X" "A" (.sum 90 "Cent") :: sums.thirds.decisions, .yes⟩}
      "third-sum-mean" = true ∧
    average [.sum 100 "Cent", .sum 20 "Euro"] = none ∧
    average [.sum 100 "Cent", .sum 100 "Cent"] = none := by decide

theorem party_and_third_equity_thresholds :
    ({party with partyEquity := .unfair} : Facts).finding "party-judgment-unfair" = true ∧
    ({single with thirdEquity := .unfair} : Facts).finding "third-judgment-unfair" false = true ∧
    ({single with thirdEquity := .manifestlyUnfair} : Facts).finding "third-nonbinding" = true ∧
    ({single with thirdEquity := .manifestlyUnfair} : Facts).finding "third-judgment-unfair" = true ∧
    ({single with thirdEquity := .unknown} : Facts).openFinding "third-judgment-unfair" = true := by decide

theorem third_failure_consequences_depend_on_standard :
    (obstruction .unable).finding "third-judgment-inability" = true ∧
    (obstruction .unwilling).finding "third-judgment-unwillingness" = true ∧
    (obstruction .delayed).finding "third-judgment-delay" = true ∧
    (obstruction .unable .free).finding "free-choice-invalid-inability" = true ∧
    (obstruction .unwilling .free).finding "free-choice-invalid-unwillingness" = true ∧
    (obstruction .delayed .free).finding "free-choice-invalid-delay" = true ∧
    (obstruction .delayed .free).finding "third-judgment-delay" false = true ∧
    (obstruction .delayed .equitable).finding "free-choice-invalid-delay" false = true ∧
    Facts.finding { (obstruction .delayed .free) with impediments := [obstacle .delayed "Y"] }
      "free-choice-invalid-delay" false = true ∧
    Facts.finding {single with standard := .free, thirdEquity := .manifestlyUnfair}
      "free-choice-invalid-delay" false = true := by decide

theorem challenge_belongs_to_contracting_parties :
    (challengeCase).finding "challenge-effective" = true ∧
    (challengeCase { challenge with reason := .threat }).finding "challenge-effective" = true ∧
    (challengeCase { challenge with reason := .fraud }).finding "challenge-effective" = true ∧
    (challengeCase { challenge with reason := .another }).finding "challenge-competence" false = true ∧
    (challengeCase { challenge with actor := "X", opponent := "A" }).finding "challenge-competence" false = true ∧
    (challengeCase { challenge with opponent := "X" }).finding "challenge-effective" false = true ∧
    (challengeCase { challenge with target := "Fremde Bestimmung" }).finding "challenge-effective" false = true := by decide

theorem challenge_promptness_and_absolute_limit_differ :
    (challengeCase { challenge with legallyPrompt := .no }).finding "challenge-effective" false = true ∧
    (challengeCase { challenge with knowledge := {} }).openFinding "challenge-effective" = true ∧
    (challengeCase { challenge with absoluteCutoff := {} }).openFinding "challenge-effective" = true ∧
    Facts.finding (challengeCase { challenge with received := seen "Zugang an letzter zulässiger Zeitmarke" 30 })
      "challenge-effective" = true ∧
    Facts.finding (challengeCase { challenge with received := seen "Zugang nach absoluter Frist" 31 })
      "challenge-excluded" = true ∧
    (challengeCase { challenge with calculatedFromTakingAt := some 14 }).finding "challenge-effective" false = true ∧
    (challengeCase { challenge with
      takenAt := seen "Abweichender Zeitpunkt des Treffens" 13,
      calculatedFromTakingAt := some 13 }).finding "challenge-effective" false = true ∧
    (collectiveChallenge .lastIndividualTaking 11).finding "challenge-effective" = true ∧
    (collectiveChallenge .lastEffectiveReceipt 14).finding "challenge-effective" = true ∧
    (collectiveChallenge .lastEffectiveReceipt 17).finding "challenge-effective" false = true ∧
    (collectiveChallenge .unknown 17).openFinding "challenge-effective" = true := by decide

private def exampleCase (id description : String) (facts : Facts) (issues : List String := []) : PackageCase :=
  ⟨"LD-" ++ id, description, facts.rules.map (·.map Effect.render), some facts.context.asOf, [], issues⟩

def package : Package := ⟨"performance-determination", "§§ 315–319 BGB – Bestimmung der Leistung durch Parteien oder Dritte",
  [exampleCase "party-ordinary" "Vertragsteil A soll die Leistung bestimmen. Im Zweifel gilt billiges Ermessen. A erklärt gegenüber B eine billige Bestimmung." party,
   exampleCase "party-free-standard" "Andere Ausgestaltung ist bestimmt. A hat hier freies Belieben und die Zweifelsregel zum billigen Ermessen greift nicht." { party with standard := .free },
   exampleCase "party-standard-open" "Die rechtliche Feststellung zum verbleibenden Zweifel über den Entscheidungsmaßstab fehlt." { party with modeDoubt := .unknown },
   exampleCase "party-own-recipient" "A hat eine Bestimmung getroffen. Der Erklärungsempfänger ist A selbst." { party with decision := recorded { partyDecision with recipient := "A" } },
   exampleCase "party-wrong-actor" "B hat bestimmt, obwohl die Bestimmung A zugewiesen ist." { party with decision := recorded { partyDecision with actor := "B" } },
   exampleCase "party-receipt-open" "A hat gegenüber B erklärt. Rechtlich maßgeblicher Zugang bleibt offen." { party with decision := recorded { partyDecision with received := { partyDecision.received with established := .unknown } } },
   exampleCase "party-unfair" "Bestimmung entspricht der Billigkeit nicht. Eine offenbare Unbilligkeit wird ausdrücklich nicht behauptet." { party with partyEquity := .unfair },
   exampleCase "party-equity-open" "Ob die zugegangene Bestimmung billig ist, bleibt offen." { party with partyEquity := .unknown },
   exampleCase "party-delay" "Partei hat noch keine Bestimmung abgegeben. Rechtlich fortwirkende Verzögerung ist festgestellt." partyDelayed,
   exampleCase "party-inability-only" "Eine Unfähigkeit ist belegt. Verzögerung ist in der vollständigen Akte nicht festgestellt." { partyDelayed with impediments := [obstacle .unable "A"] },
   exampleCase "party-delay-by-unassigned" "Der Umstand betrifft nur B, obwohl ausschließlich A die Leistung bestimmen soll." { partyDelayed with impediments := [obstacle .delayed "B"] },
   exampleCase "counterperformance" "Versprochene Gegenleistung in noch unbestimmtem Umfang. A ist deren Gläubiger, der gesetzliche Zweifelsfall zum Bestimmungsrecht liegt vor." priceCase,
   exampleCase "counter-no-promise" "Eine Gegenleistung wurde ausdrücklich nicht versprochen." { priceCase with counterperformance := { price with promised := .no } },
   exampleCase "counter-already-quantified" "Umfang der versprochenen Gegenleistung ist rechtlich bereits bestimmt." { priceCase with counterperformance := { price with magnitudeUndetermined := .no } },
   exampleCase "counter-creditor-open" "Forderungsberechtigung von A ist noch offen." { priceCase with counterperformance := { price with creditorOfExactlyThisCounterperformance := .unknown } },
   exampleCase "counter-other-authority" "Ein anderer Vertragsteil ist durch eine klare Bestimmungszuweisung bestimmt." { priceCase with authority := .party "B" },
   exampleCase "third-equity" "Der beauftragte Dritte erklärt einem Vertragschließenden seine Bestimmung. Rechtlicher Zweifelsfall für billiges Ermessen." single,
   exampleCase "third-second-recipient" "Der beauftragte Dritte erklärt gegenüber dem zweiten Vertragschließenden." { single with thirds := ⟨[{thirdX with recipient := "B"}], .yes⟩ },
   exampleCase "third-outsider-recipient" "Der beauftragte Dritte hat ausschließlich gegenüber einem Außenstehenden erklärt." { single with thirds := ⟨[{thirdX with recipient := "Z"}], .yes⟩ },
   exampleCase "third-outsider-recipient-open-record" "Bekannt ist nur eine Erklärung beim Außenstehenden. Der weitere Erklärungsbestand ist offen."
     { single with thirds := ⟨[{thirdX with recipient := "Z"}], .unknown⟩ },
   exampleCase "third-explicit-free-standard" "Der Dritte soll nach dem Vertrag ausdrücklich nach freiem Belieben entscheiden." { single with standard := .free },
   exampleCase "third-consensus" "Zwei berufene Dritte haben jeweils dieselbe kanonisch zugeordnete Bestimmung erklärt." several,
   exampleCase "third-disagreement" "Zwei berufene Dritte haben verschiedene Leistungsbeschreibungen erklärt." { several with thirds := ⟨[thirdX, {thirdY with content := .terms "Anderer Inhalt"}], .yes⟩ },
   exampleCase "third-missing-vote-open" "Eine Erklärung ist belegt. Zum zweiten Dritten ist der Prüfbestand unvollständig." { several with thirds := ⟨[thirdX], .unknown⟩ },
   exampleCase "third-dissent-ineffective-in-open-record" "Vom zweiten Dritten ist nur eine abweichende Angabe gegenüber einem Außenstehenden bekannt. Seine maßgeblichen Erklärungen sind noch nicht vollständig ermittelt."
     { several with thirds := ⟨[thirdX, {thirdY with recipient := "Z", content := .terms "Anderer Inhalt"}], .unknown⟩ },
   exampleCase "third-retry-future-in-dossier" "Die bereits wirksame Bestimmung von X wird bei t20 neben einem erst später an einen Außenstehenden gerichteten Versuch im Bestand ausgewertet."
     (withInvalidRetry 20),
   exampleCase "third-retry-surely-misaddressed" "Auch nach dem späteren fehladressierten Versuch bleibt die bereits wirksame Bestimmung von X für den Vergleich verfügbar."
     (withInvalidRetry 25),
   exampleCase "third-contrary-concurrence" "Ein anderer vertraglicher kollektiver Maßstab steht für die Inhaltsbestimmung fest." { several with concurrenceDoubt := .no },
   exampleCase "mean-exact" "Drei gleichartige, nicht übereinstimmende Summen sind vollständig wirksam erklärt. Das Ergebnis lautet genau 380/3 Cent." sums,
   exampleCase "mean-without-unanimity" "Für Übereinstimmung ist der Zweifelsfall verneint. Für vollständig verschiedene gleichartige Summen ist die eigenständige Durchschnittsregel festgestellt." { sums with concurrenceDoubt := .no },
   exampleCase "mean-rule-open" "Ob für verschiedene Summen die gesetzliche Durchschnittsregel eingreift, ist offen." { sums with sumDoubt := .unknown },
   exampleCase "mean-incomplete" "Die vollständige Akte belegt die für einen Mittelwert notwendige dritte Bestimmung gerade nicht." { sums with thirds := ⟨sums.thirds.decisions.take 2, .yes⟩ },
   exampleCase "mean-duplicate" "Derselbe Dritte ist in der Akte mit zwei Bestimmungen vertreten. Es fehlt eine Feststellung, welche maßgeblich ist."
     { sums with thirds := ⟨determination "X" "A" (.sum 90 "Cent") :: sums.thirds.decisions, .yes⟩ }
     ["Konkrete Zuordnung für den Dritten ist widersprüchlich. Ein Durchschnitt aus einer willkürlich ausgewählten Erklärung bleibt offen."],
   exampleCase "mean-different-units" "Bezeichnete Geldbeträge stehen ohne vereinbarte Umrechnung in verschiedenen Einheiten." { several with thirds := ⟨[determination "X" "A" (.sum 110 "Cent"), determination "Y" "B" (.sum 120 "Euro")], .yes⟩ },
   exampleCase "third-unfair" "Der Dritte hatte nach billigem Ermessen zu entscheiden. Unbilligkeit steht fest, offenbare Unbilligkeit ist verneint." { single with thirdEquity := .unfair },
   exampleCase "third-manifestly-unfair" "Eine bereits wirksam erklärte Drittbestimmung ist als offenbar unbillig festgestellt." { single with thirdEquity := .manifestlyUnfair },
   exampleCase "third-equity-open" "Eine Drittbestimmung ist erklärt. Ihre offenbare Unbilligkeit ist ungeklärt." { single with thirdEquity := .unknown },
   exampleCase "third-inability" "Beauftragter Dritter soll billig bestimmen und kann die Bestimmung rechtlich nicht treffen." (obstruction .unable),
   exampleCase "third-unwilling" "Beauftragter Dritter soll billig bestimmen und will die Bestimmung rechtlich nicht treffen." (obstruction .unwilling),
   exampleCase "third-delay" "Beauftragter Dritter soll billig bestimmen und verzögert die Bestimmung rechtlich erheblich." (obstruction .delayed),
   exampleCase "free-inability" "Bestimmung nach freiem Belieben sollte durch Dritten erfolgen. Rechtliches Nichtkönnen festgestellt." (obstruction .unable .free),
   exampleCase "free-unwilling" "Bestimmung nach freiem Belieben sollte durch Dritten erfolgen. Rechtliches Nichtwollen festgestellt." (obstruction .unwilling .free),
   exampleCase "free-delay" "Bestimmung nach freiem Belieben sollte durch Dritten erfolgen. Rechtlich erhebliche Verzögerung festgestellt." (obstruction .delayed .free),
   exampleCase "free-delay-by-unassigned" "Die Verzögerung betrifft einen anderen, für diese Leistung nicht zuständigen Dritten."
     { (obstruction .delayed .free) with impediments := [obstacle .delayed "Y"] },
   exampleCase "free-already-determined" "Der nach freiem Belieben eingesetzte Dritte hat ausdrücklich bereits bestimmt. Eine besonders unbillige Wirkung wird behauptet." { single with standard := .free, thirdEquity := .manifestlyUnfair },
   exampleCase "challenge-error" "A ficht die getroffene Drittbestimmung gegenüber B wegen festgestellten Irrtums unverzüglich und vor der absoluten Grenze an." challengeCase,
   exampleCase "challenge-threat" "A ficht aus demselben rechtlich geeigneten Zeitablauf wegen rechtlich bejahter Drohung an." (challengeCase { challenge with reason := .threat }),
   exampleCase "challenge-fraud" "A ficht wegen rechtlich festgestellter arglistiger Täuschung an." (challengeCase { challenge with reason := .fraud }),
   exampleCase "challenge-different-reason" "Der geltend gemachte Grund gehört zu keinem der drei gesetzlichen Tatbestände." (challengeCase { challenge with reason := .another }),
   exampleCase "challenge-third-actor" "Der Dritte selbst möchte die von ihm getroffene Bestimmung anfechten." (challengeCase { challenge with actor := "X", opponent := "A" }),
   exampleCase "challenge-wrong-opponent" "A richtet seine Anfechtung gegen den Dritten statt gegen B." (challengeCase { challenge with opponent := "X" }),
   exampleCase "challenge-wrong-determination" "Die Eingabe bezeichnet eine andere als die wirksam erklärte Drittbestimmung." (challengeCase { challenge with target := "Fremde Bestimmung" }),
   exampleCase "challenge-not-prompt" "Zugang liegt vor der absoluten Grenze, die konkrete Anfechtung ist jedoch nicht unverzüglich." (challengeCase { challenge with legallyPrompt := .no }),
   exampleCase "challenge-knowledge-open" "Kenntnis von dem entscheidenden Anfechtungsgrund ist offen." (challengeCase { challenge with knowledge := {} }),
   exampleCase "challenge-cutoff-open" "Die rechtlich richtige absolute Grenze wurde noch nicht festgestellt." (challengeCase { challenge with absoluteCutoff := {} }),
   exampleCase "challenge-at-cutoff" "Die Erklärung ging genau zur letzten zulässigen eingetragenen Zeitmarke zu." (challengeCase { challenge with received := seen "Zugang an letzter zulässiger Zeitmarke" 30 }),
   exampleCase "challenge-after-cutoff" "Die Anfechtung wird unverzüglich erklärt. Der rechtliche Zugang liegt nach der absoluten Grenze." (challengeCase { challenge with received := seen "Zugang nach absoluter Frist" 31 }),
   exampleCase "challenge-counts-from-receipt" "Die angegebene absolute Grenze ist fälschlich ab Zugang der Drittbestimmung t14 statt ab ihrer Vornahme t11 berechnet." (challengeCase { challenge with calculatedFromTakingAt := some 14 }),
   exampleCase "challenge-wrong-taking-time" "Die als Fristbeginn vorgegebene Zeit der Bestimmung stimmt nicht mit dem Vorgang überein." (challengeCase { challenge with
     takenAt := seen "Abweichender Zeitpunkt des Treffens" 13, calculatedFromTakingAt := some 13 }),
   exampleCase "challenge-collective-taking" "Der Kollektivanker folgt in dieser Modellvariante dem letzten tatsächlichen Treffen eines Einzelbetrags bei t11."
     (collectiveChallenge .lastIndividualTaking 11),
   exampleCase "challenge-collective-receipt" "Der Kollektivanker folgt in dieser Modellvariante dem letzten rechtserheblichen Zugang bei t14."
     (collectiveChallenge .lastEffectiveReceipt 14),
   exampleCase "challenge-collective-free-time-blocked" "Der angegebene kollektive Fristbeginn bei t17 widerspricht dem belegten letzten Zugang bei t14."
     (collectiveChallenge .lastEffectiveReceipt 17),
   exampleCase "challenge-collective-anchor-open" "Zur maßgeblichen rechtlichen Anknüpfung bei der Summenbestimmung fehlt der Befund."
     (collectiveChallenge .unknown 17)]⟩

end GermanLegalLean.BGB.PerformanceDetermination
