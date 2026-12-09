import GermanLegalLean.Statutes.BGB.TestamentaryLegacyChoice
import GermanLegalLean.Statutes.BGB.PerformanceDetermination

namespace GermanLegalLean.BGB.TestamentaryPurposeLegacy

open InheritanceAcceptance (Observed)
open TestamentaryLegacyChoice (Matter MatterKey Assignment Notice Completion Coverage)
open PerformanceDetermination (Content Equity ExactAmount Impediment ChallengeReason)

private def purposeId := "bgb.2156.1.purpose-set-by-testator-equitable-performance-determination"
private def analogyId := "bgb.2156.2.corresponding-application-of-performance-determination-rules"
private def objectRef := "bgb.2065.2.1.third-party-cannot-determine-benefit-object"

private def fact (label : String) (evidence : Evidence) (sources : List String) : Guard := .fact label evidence sources
private def gap (label : String) (sources : List String) (evidence : Evidence := .unknown) : Guard :=
  fact label (if evidence == .disputed then .disputed else .unknown) sources

private def emit (id subject result : String) (sources : List String) (g : Guard) (atTime : Option Tick := none) :
    Branch String :=
  ⟨id, sources, subject, result, g, if g.established then atTime else none⟩

private def distinct (values : List String) : Bool :=
  values.all (!·.isEmpty) && values.length == values.eraseDups.length

inductive Authority where
  | bearer (record : Assignment)
  | thirdPersons (records : List Assignment)
  | elsewhere (identified : Evidence)
  | unknown | disputed
  deriving Repr

inductive Standard where
  | byEquity | freeDiscretion | expresslyDifferent | unknown | disputed
  deriving Repr

structure Purpose where
  matter : Matter
  legatee : String
  purpose : String
  benefitAttributedToLegatee : Evidence := .unknown
  purposeFixedByTestator : Evidence := .unknown
  authority : Authority := .unknown
  standard : Standard := .unknown
  deriving Repr

def Purpose.guards (p : Purpose) : Guard :=
  let standard := match p.standard with
    | .byEquity => Evidence.yes
    | .freeDiscretion | .expresslyDifferent => Evidence.no
    | .unknown => Evidence.unknown
    | .disputed => Evidence.disputed
  .all [p.matter.guard .purpose, .check "Bedachter, Beschwerter und der konkret festgelegte Vermächtniszweck sind bezeichnet"
      (!p.legatee.isEmpty && p.legatee != p.matter.burden.holder && !p.purpose.isEmpty),
    fact "Der bezeichnete Bedachte ist im geprüften Vermächtnissachverhalt bestimmt" p.benefitAttributedToLegatee [purposeId],
    fact "Erblasser hat den Zweck dieser Zuwendung selbst festgelegt" p.purposeFixedByTestator [purposeId],
    fact "Die Leistung soll für diese Zwecksetzung nach billigem Ermessen bestimmt werden" standard [purposeId]]

def Purpose.bearer (p : Purpose) : String := p.matter.burden.holder

def Purpose.thirds (p : Purpose) : List String :=
  match p.authority with
  | .thirdPersons assignments => assignments.map (·.appointed)
  | _ => []

def Purpose.counterparties (p : Purpose) : List String := [p.bearer, p.legatee]

def Purpose.bearerAssignment (p : Purpose) : Guard :=
  let refs := [purposeId, analogyId, PerformanceDetermination.partyEquitySource]
  .all [p.guards, match p.authority with
    | .bearer source => source.guard p.matter p.bearer refs
    | .thirdPersons _ => .bottom
    | .elsewhere verified => if verified == .yes then .bottom
      else gap "Die Zuweisung an eine andere Position ist bestimmt" refs verified
    | .unknown => gap "Zuweisung an den Beschwerten ist für diesen Zweck geprüft" refs
    | .disputed => fact "Zuweisung an den Beschwerten ist streitig" .disputed refs]

def Purpose.thirdAssignment (p : Purpose) : Guard :=
  let refs := [purposeId, analogyId, PerformanceDetermination.thirdEquitySource]
  .all [p.guards, match p.authority with
    | .thirdPersons entries => .all [
      .check "Eingesetzte Dritte sind vollständig bezeichnet und weder Testator noch Beteiligte"
        (!entries.isEmpty && distinct p.thirds &&
          p.thirds.all (fun who => who != p.matter.scope.key.testator && !p.counterparties.contains who)),
      .all (entries.map (fun a => a.guard p.matter a.appointed refs))]
    | .bearer _ => .bottom
    | .elsewhere verified => if verified == .yes then .bottom
      else gap "Eine anderweitige Zuweisung dieser Aufgabe ist bestimmt" refs verified
    | .unknown => gap "Zuweisung an die bezeichneten Dritten ist für diesen Zweck geprüft" refs
    | .disputed => fact "Zuweisung an Dritte ist streitig" .disputed refs]

def Purpose.allowed (p : Purpose) : Guard := .any [p.bearerAssignment, p.thirdAssignment]

structure Determination where
  matter : MatterKey
  decision : Completion
  chosen : Content
  refersToExactlyThisPurpose : Evidence := .unknown
  notice : Notice
  deriving Repr

def Determination.declared (d : Determination) (p : Purpose) (asThird : Bool) : Guard :=
  let source := if asThird then PerformanceDetermination.thirdDeliverySource else PerformanceDetermination.partyDeliverySource
  let refs := [purposeId, analogyId, source]
  let recipient := if asThird then d.notice.recipient else p.legatee
  if d.matter != p.matter.key then .bottom
  else .all [
    if asThird then .all [p.thirdAssignment,
        .check "Bestimmender ist ein eingesetzter Dritter und erklärt gegenüber Beschwertem oder Bedachtem"
          (p.thirds.contains d.notice.actor && p.counterparties.contains recipient)]
    else p.bearerAssignment,
    d.chosen.known source,
    fact "Der Erklärende bestimmt die Leistung für die ausgewiesene Zwecksetzung und Verpflichtung"
      d.refersToExactlyThisPurpose refs,
    d.decision.guard p.matter [d.notice] refs,
    d.notice.effective p.matter (if asThird then d.notice.actor else p.bearer) recipient refs]

def Determination.signature (d : Determination) : String := d.decision.id

structure Decisions where
  matter : MatterKey
  claims : List Determination
  complete : List Coverage
  deriving Repr

def Decisions.relevant (d : Decisions) (p : Purpose) : List Determination :=
  d.claims.filter (·.matter == p.matter.key)

def Decisions.forActor (d : Decisions) (p : Purpose) (who : String) : List Determination :=
  (d.relevant p).filter (·.notice.actor == who)

def Decisions.checkedHistory (d : Decisions) (p : Purpose) (who : String) (refs : List String) : Guard :=
  let m := p.matter
  let acts := d.relevant p
  if d.matter != m.key then gap "Erklärungsakte gehört zu derselben Zweckbestimmung" refs
  else .all [
    if distinct (acts.map (·.decision.id)) && distinct (acts.map (·.notice.id)) then .top
    else fact "Kennungen der Bestimmungs- und Erklärungsakte sind nicht eindeutig" .disputed refs,
    .any ((d.complete.filter (·.chooser == who)).map (·.guard m who m.scope.asOf refs) ++
      [gap "Die Erklärungen dieser Person sind bis zum Stichtag vollständig erhoben" refs])]

def Decisions.eligible (d : Decisions) (p : Purpose) (who : String) (asThird : Bool) : List Determination :=
  (d.forActor p who).filter (fun a => !(a.declared p asThird).established false)

def Decisions.componentGuard (d : Decisions) (p : Purpose) (who : String) (asThird : Bool) : Guard :=
  let source := if asThird then PerformanceDetermination.thirdDeliverySource else PerformanceDetermination.partyDeliverySource
  let refs := [analogyId, source]
  .all [d.checkedHistory p who refs, match d.eligible p who asThird with
    | [] => .bottom
    | [a] => a.declared p asThird
    | _ => fact "Mehrere mögliche Bestimmungen derselben Person erfordern eine eigenständige zeitliche und rechtliche Zuordnung" .disputed refs]

def Decisions.component (d : Decisions) (p : Purpose) (who : String) (asThird : Bool) : Option Determination :=
  if !(d.componentGuard p who asThird).established then none else (d.eligible p who asThird).head?

inductive GroupAnchor where
  | lastDetermined | lastReceipt | unknown | disputed
  deriving Repr

structure Collective where
  key : MatterKey
  id : String
  useStatutoryJointDefault : Evidence := .unknown
  sumItselfAssigned : Evidence := .unknown
  useStatutoryAverageDefault : Evidence := .unknown
  legalAnchor : GroupAnchor := .unknown
  appliedAt : Observed := {}
  correspondsToTheseParts : Evidence := .unknown
  deriving Repr

inductive ResultContent where
  | determined (content : Content)
  | average (amount : ExactAmount)
  deriving Repr

def ResultContent.description : ResultContent → String
  | .determined (.terms t) => t
  | .determined (.sum v u) => s!"{v} {u}"
  | .determined .unknown => "offen"
  | .determined .disputed => "streitig"
  | .average a => a.render

structure Result where
  id : String
  takenAt : Tick
  effectiveAt : Tick
  value : ResultContent
  deriving Repr

structure EquityReview where
  matter : MatterKey
  target : String
  purpose : String
  asOf : Tick
  checked : Equity := .unknown
  deriving Repr

def EquityReview.on (e : EquityReview) (p : Purpose) (target : String) (source : String) (manifestOnly : Bool) : Guard :=
  if e.matter != p.matter.key || e.target != target || e.purpose != p.purpose || e.asOf != p.matter.scope.asOf then
    gap "Billigkeitsbeurteilung ist derselben Bestimmung, Leistung, Zwecksetzung und rechtlichen Bewertung zugeordnet" [source, analogyId]
  else e.checked.within source manifestOnly

structure Obstacle where
  matter : MatterKey
  person : String
  impediment : Impediment
  atEvent : Observed := {}
  persists : Evidence := .unknown
  noTimelyOperativeDeterminationForImpediment : Evidence := .unknown
  deriving Repr

def Obstacle.qualifies (w : Obstacle) (p : Purpose) (people : List String) (kind : Impediment) (source : String) : Guard :=
  let refs := [analogyId, source]
  if w.matter != p.matter.key then .bottom
  else .all [
    .check "Hindernis betrifft die ausgewiesene Bestimmungsart und eine genau dafür berufene Person"
      (people.contains w.person && w.impediment == kind),
    w.atEvent.byTime kind.describe p.matter.scope.asOf refs,
    match w.atEvent.time with
    | some t => .check "Hindernis ist nach oder beim Erbfall für die Aufgabe eingetreten" (p.matter.scope.key.fall ≤ t)
    | none => gap "Ereigniszeit des konkreten Hindernisses ist festgestellt" refs,
    fact "Hindernis besteht für gerade diese Bestimmungspflicht fort" w.persists refs,
    fact "Keine bereits rechtzeitig und wirksam getroffene Bestimmung sperrt die Ersatzbestimmung"
      w.noTimelyOperativeDeterminationForImpediment refs]

structure Review where
  p : Purpose
  file : Decisions
  collective : Option Collective := none
  equity : Option EquityReview := none
  obstacles : List Obstacle := []
  obstaclesComplete : Evidence := .unknown
  deriving Repr

def Review.bearerDetermination (f : Review) : Guard :=
  .all [f.p.bearerAssignment, f.file.componentGuard f.p f.p.bearer false]

def Review.thirdDeclarations (f : Review) : Guard :=
  .all [f.p.thirdAssignment, .all (f.p.thirds.map (f.file.componentGuard f.p · true))]

def Review.thirdComponents (f : Review) : Option (List Determination) :=
  if !(f.thirdDeclarations.established) then none
  else f.p.thirds.mapM (f.file.component f.p · true)

private def latestTimes (entries : List (Option Tick)) : Option Tick :=
  (entries.mapM id).map (·.foldl max 0)

def Review.groupTime (f : Review) (c : Collective) (components : List Determination) : Guard :=
  let refs := [analogyId, PerformanceDetermination.limitSource]
  let m := f.p.matter
  let eachMade := latestTimes (components.map (·.decision.made.time))
  let eachReceipt := latestTimes (components.map fun d => (d.notice.stamp m).map (·.time))
  let checkTime := match c.legalAnchor with
    | .lastDetermined => if eachMade.isSome then .check "Rechtliche Kollektivbestimmung knüpft an die zuletzt getroffene Einzelbestimmung an"
        (c.appliedAt.time == eachMade) else gap "Sämtliche Einzelbestimmungen sind datiert" refs
    | .lastReceipt => if eachReceipt.isSome then .check "Rechtliche Kollektivbestimmung knüpft an den letzten maßgeblichen Zugang an"
        (c.appliedAt.time == eachReceipt) else gap "Sämtliche Zugänge sind datiert" refs
    | .unknown => gap "Rechtlicher Zeitanker der vollständigen gemeinsamen Bestimmung ist bestimmt" refs
    | .disputed => fact "Rechtlicher Zeitanker der kollektiven Bestimmung ist streitig" .disputed refs
  .all [.check "Gemeinsame Bestimmung ist im selben Zweckvermächtnis als eigener Vorgang bezeichnet"
      (c.key == m.key && !c.id.isEmpty && !components.any (·.decision.id == c.id)),
    c.appliedAt.byTime "Rechtlich maßgebliche Vollendung der kollektiven Bestimmung" m.scope.asOf refs,
    fact "Kollektivakt bezieht sich auf genau die vollständig geprüften Einzelbestimmungen" c.correspondsToTheseParts refs,
    checkTime]

def Review.unanimityRequired (f : Review) : Guard :=
  let refs := [analogyId, PerformanceDetermination.unanimitySource]
  .all [f.p.thirdAssignment, .check "Mehrere eingesetzte Dritte sind zur Bestimmung berufen" (1 < f.p.thirds.length),
    match f.collective with
    | none => gap "Gesetzliche Zweifelsregel gilt für das Zusammenwirken dieser zur Bestimmung Berufenen" refs
    | some c => .all [.check "Auslegung der kollektiven Bestimmung betrifft genau diese Aufgabe" (c.key == f.p.matter.key),
      fact "Die Verfügung enthält für dieses Zusammenwirken keinen anderen rechtlich einschlägigen Grundsatz"
        c.useStatutoryJointDefault refs]]

def Review.consensus (f : Review) : Guard :=
  let refs := [analogyId, PerformanceDetermination.unanimitySource]
  .all [f.unanimityRequired, f.thirdDeclarations,
    match f.collective, f.thirdComponents with
    | some c, some choices => .all [f.groupTime c choices, .check "Alle Dritten erklären dieselbe Bestimmung"
        (PerformanceDetermination.unanimous (choices.map (·.chosen)))]
    | _, _ => gap "Die vollständige Gruppenbestimmung und ihre rechtliche Zuordnung sind festgestellt" refs]

def Review.mean (f : Review) : Option ExactAmount :=
  f.thirdComponents.bind (fun choices => PerformanceDetermination.average (choices.map (·.chosen)))

def Review.averageApplies (f : Review) : Guard :=
  let refs := [analogyId, PerformanceDetermination.averageSource]
  .all [f.p.thirdAssignment, .check "Die Bestimmung ist mehreren Dritten zugewiesen" (1 < f.p.thirds.length),
    f.thirdDeclarations, match f.collective, f.thirdComponents with
    | some c, some choices => .all [f.groupTime c choices,
        fact "Gerade die Bestimmung einer Summe des Vermächtnisses ist als Aufgabe vergeben" c.sumItselfAssigned refs,
        fact "Bei unterschiedlichen Summen gilt nach geprüfter Auslegung die Durchschnittsregel" c.useStatutoryAverageDefault refs,
        .check "Unterschiedliche festgestellte Summen besitzen dieselbe Einheit" f.mean.isSome]
    | _, _ => gap "Alle rechtlich maßgeblichen Bestimmungen der Summen und ihr gemeinsamer Zeitanker sind festgestellt" refs]

def Review.thirdDetermination (f : Review) : Guard :=
  .any [.all [f.thirdDeclarations, .check "Genau ein Dritter ist zur Bestimmung berufen" (f.p.thirds.length == 1)],
    f.consensus, f.averageApplies]

private def singleResult (d : Determination) (m : Matter) : Option Result := do
  let taken ← d.decision.made.time
  let access ← (d.notice.stamp m).map (·.time)
  some ⟨d.decision.id, taken, access, .determined d.chosen⟩

def Review.bearerResult (f : Review) : Option Result :=
  (f.file.component f.p f.p.bearer false).bind (singleResult · f.p.matter)

def Review.thirdResult (f : Review) : Option Result := do
  if !f.thirdDetermination.established then none
  else
    let ds ← f.thirdComponents
    match ds with
    | [one] => singleResult one f.p.matter
    | first :: _ :: _ =>
      let c ← f.collective
      let taken ← c.appliedAt.time
      let effective ← latestTimes (ds.map fun d => (d.notice.stamp f.p.matter).map (·.time))
      if f.averageApplies.established then
        f.mean.map (fun n => ⟨c.id, taken, max taken effective, .average n⟩)
      else some ⟨c.id, taken, max taken effective, .determined first.chosen⟩
    | [] => none

def Review.assessedEquity (f : Review) (result : Option Result) (source : String) (manifestOnly : Bool) : Guard :=
  match f.equity, result with
  | some evidence, some settled => evidence.on f.p settled.id source manifestOnly
  | _, _ => gap "Billigkeitsmaßstab ist für diese genau bestimmte Leistung bewertet" [source, analogyId]

def Review.bearerBinding (f : Review) : Guard :=
  .all [f.bearerDetermination, f.assessedEquity f.bearerResult PerformanceDetermination.partyBindingSource false]

def Review.bearerUnfair (f : Review) : Guard :=
  .all [f.bearerDetermination, .deny (f.assessedEquity f.bearerResult PerformanceDetermination.partyJudgmentSource false)]

def Review.thirdManifestlyUnfair (f : Review) : Guard :=
  .all [f.thirdDetermination, f.assessedEquity f.thirdResult PerformanceDetermination.manifestSource true]

def Review.thirdPassesManifestThreshold (f : Review) : Guard :=
  .all [f.thirdDetermination, .deny (f.assessedEquity f.thirdResult PerformanceDetermination.manifestSource true)]

def Review.qualifiedObstacle (f : Review) (obstacle : Obstacle) (asThird : Bool) (kind : Impediment) : Guard :=
  let source := if asThird then PerformanceDetermination.thirdLapseSource else PerformanceDetermination.partyDelaySource
  let role := if asThird then f.p.thirds else [f.p.bearer]
  let identified := if asThird then f.thirdResult else f.bearerResult
  let coherence := match obstacle.atEvent.time, identified with
    | some t, some actual =>
      if actual.effectiveAt ≤ t && obstacle.noTimelyOperativeDeterminationForImpediment == .yes then
        fact "Die behauptete Säumnis widerspricht einer bereits wirksam erklärten konkreten Bestimmung" .disputed [source, analogyId]
      else .top
    | _, _ => .top
  .all [obstacle.qualifies f.p role kind source, coherence]

def Review.impeded (f : Review) (asThird : Bool) (kind : Impediment) : Guard :=
  let source := if asThird then PerformanceDetermination.thirdLapseSource else PerformanceDetermination.partyDelaySource
  .all [if asThird then f.p.thirdAssignment else .all [f.p.bearerAssignment, .check "Zugrunde liegt eine Verzögerung des Beschwerten"
      (kind == .delayed)],
    .any [(f.obstacles.filter (·.impediment == kind)).map (f.qualifiedObstacle · asThird kind) |> .any,
      fact "Ein weiteres rechtlich einschlägiges Hindernis ist bei vollständiger Akte belegt"
        (absentEvidence f.obstaclesComplete) [source, analogyId]]]

def Review.byJudgment (f : Review) : Guard :=
  .any [f.bearerUnfair, f.impeded false .delayed, f.thirdManifestlyUnfair,
    .any (Impediment.all.map (f.impeded true ·))]

structure ContestWindow where
  matter : MatterKey
  determination : String
  determinedAt : Tick
  firstExcluded : Tick
  thirtyYearsLegallyDetermined : Evidence := .unknown
  deriving Repr

structure Contest where
  matter : MatterKey
  determination : String
  notice : Notice
  reason : ChallengeReason := .unknown
  groundLegallyEstablishedForThisDecision : Evidence := .unknown
  knowledge : Observed := {}
  actualKnowledgeOfGroundByIssuer : Evidence := .unknown
  knowledgePrecedesSameTickDispatch : Evidence := .unknown
  independentlyPrompt : Evidence := .unknown
  upperLimit : Option ContestWindow := none
  deriving Repr

def Contest.other (c : Contest) (p : Purpose) : Option String :=
  if c.notice.actor == p.bearer then some p.legatee
  else if c.notice.actor == p.legatee then some p.bearer else none

def Contest.eligible (c : Contest) (f : Review) : Guard :=
  let refs := [analogyId, PerformanceDetermination.avoidGroundSource]
  let p := f.p
  if c.matter != p.matter.key then gap "Anfechtung betrifft genau dieselbe Zweckbestimmung" refs
  else .all [f.thirdDetermination,
    match f.thirdResult with
    | some result => .check "Angefochten wird die konkret wirksam erklärte Drittbestimmung" (c.determination == result.id)
    | none => gap "Die genau angefochtene Drittbestimmung und ihr Zeitpunkt sind festgestellt" refs,
    .check "Anfechtender ist der Beschwerte oder der Bedachte" (c.other p).isSome,
    c.reason.qualifies, fact "Anfechtungsgrund betrifft materiell genau die konkret bestimmte Leistung"
      c.groundLegallyEstablishedForThisDecision refs]

def Contest.addressed (c : Contest) (f : Review) : Guard :=
  let refs := [analogyId, PerformanceDetermination.oppositionSource]
  .all [c.eligible f,
    match c.other f.p with
    | some opponent => c.notice.effective f.p.matter c.notice.actor opponent refs
    | none => .bottom,
    match f.thirdResult, c.notice.declared.time with
    | some actual, some issue => .check "Anfechtung ist erklärt, nachdem die Drittbestimmung wirksam geworden ist"
        (actual.effectiveAt ≤ issue)
    | _, _ => gap "Drittbestimmung und Anfechtung sind zeitlich zugeordnet" refs]

def Contest.prompt (c : Contest) (f : Review) : Guard :=
  let refs := [analogyId, PerformanceDetermination.promptSource]
  .all [c.addressed f,
    c.knowledge.byTime "Die anfechtende Person hat Kenntnis von genau ihrem Anfechtungsgrund erlangt" f.p.matter.scope.asOf refs,
    fact "Die nachgewiesene Kenntnis gilt für diese Bestimmung und den bestimmten Anfechtenden"
      c.actualKnowledgeOfGroundByIssuer refs,
    match f.thirdResult, c.knowledge.time, c.notice.declared.time with
    | some result, some learns, some issue =>
      .all [.check "Kenntnis vom konkret vorliegenden Anfechtungsgrund nach Vornahme der Bestimmung und spätestens bei Abgabe"
          (result.takenAt ≤ learns && learns ≤ issue),
        if learns == issue then fact "Kenntnis ging der Abgabe an derselben Zeitmarke voraus"
          c.knowledgePrecedesSameTickDispatch refs else .top]
    | _, _, _ => gap "Vornahme der Bestimmung, Kenntnis vom Anfechtungsgrund und Abgabe sind datiert" refs,
    fact "Die tatsächlich erhobene Anfechtung ist rechtlich unverzüglich nach der Kenntnis erfolgt"
      c.independentlyPrompt refs]

def Contest.cutoff (c : Contest) (f : Review) (byDeadline : Bool) : Guard :=
  let m := f.p.matter
  let refs := [analogyId, PerformanceDetermination.limitSource]
  match c.upperLimit, f.thirdResult, c.notice.stamp m with
  | some window, some d, some stamp =>
    if window.matter != m.key || window.determination != d.id || window.determinedAt != d.takenAt then
      gap "Dreißigjahresgrenze wurde genau seit Treffen der angefochtenen Bestimmung ermittelt" refs
    else .all [fact "Absolute Dreißigjahresgrenze ist für diese Bestimmung rechtlich ermittelt"
        window.thirtyYearsLegallyDetermined refs,
      .check "Die ermittelte Ausschlussgrenze folgt dem Treffen der Bestimmung" (d.takenAt < window.firstExcluded),
      if byDeadline then .check "Wirksamer Zugang der Anfechtung liegt vor Ablauf der Ausschlussgrenze"
        (stamp.time < window.firstExcluded)
      else .check "Beim wirksamen Zugang der Anfechtung ist die absolute Ausschlussgrenze erreicht"
        (window.firstExcluded ≤ stamp.time)]
  | _, _, _ => gap "Tatsächliche Vornahme, qualifizierter Zugang und zugeordnete Ausschlussgrenze sind festgestellt" refs

def Contest.effective (c : Contest) (f : Review) : Guard :=
  .all [c.prompt f, c.cutoff f true]

def Contest.absolutelyExcluded (c : Contest) (f : Review) : Guard :=
  .all [c.addressed f, c.cutoff f false]

inductive Basis where
  | bearerUnfair | bearerDelay | manifestlyUnfairThird | thirdObstacle (kind : Impediment)
  deriving Repr

def Basis.forReview (b : Basis) (f : Review) : Guard :=
  match b with
  | .bearerUnfair => f.bearerUnfair
  | .bearerDelay => f.impeded false .delayed
  | .manifestlyUnfairThird => f.thirdManifestlyUnfair
  | .thirdObstacle kind => f.impeded true kind

def Basis.source : Basis → String
  | .bearerUnfair => PerformanceDetermination.partyJudgmentSource
  | .bearerDelay => PerformanceDetermination.partyDelaySource
  | .manifestlyUnfairThird => PerformanceDetermination.thirdReplacementSource
  | .thirdObstacle _ => PerformanceDetermination.thirdLapseSource

private def beforeJudgment (trigger : Option Tick) (judgment : Tick) (src : String) : Guard :=
  match trigger with
  | some t =>
    if t == judgment then gap "Reihenfolge bei gleicher Zeitmarke ist für den Urteilsgrund rechtlich bestimmt" [src, analogyId]
    else .check "Der tatsächliche Ersatzgrund liegt vor dem Gerichtsurteil" (t < judgment)
  | none => gap "Der für diese Rechtsfolge maßgebliche Ersatzgrund ist datiert" [src, analogyId]

def Review.obstacleBefore (f : Review) (asThird : Bool) (kind : Impediment) (judgment : Tick) (source : String) : Guard :=
  .any ((f.obstacles.filter (·.impediment == kind)).map (fun obstacle =>
    .all [f.qualifiedObstacle obstacle asThird kind, beforeJudgment obstacle.atEvent.time judgment source]) ++
    [fact "Weitere Ersatzgründe derselben Art vor Erlass sind in der Verfahrensakte vollständig bestimmt"
      (absentEvidence f.obstaclesComplete) [source, analogyId]])

def Basis.begunBefore (b : Basis) (f : Review) (judgment : Tick) : Guard :=
  match b with
  | .bearerUnfair => beforeJudgment (f.bearerResult.map (·.effectiveAt)) judgment b.source
  | .manifestlyUnfairThird => beforeJudgment (f.thirdResult.map (·.effectiveAt)) judgment b.source
  | .bearerDelay => f.obstacleBefore false .delayed judgment b.source
  | .thirdObstacle kind => f.obstacleBefore true kind judgment b.source

structure Judgment where
  matter : MatterKey
  court : String
  id : String
  basis : Basis
  adopted : Observed := {}
  enforceableOrOtherwiseOperative : Observed := {}
  determined : Content := .unknown
  legallyDeterminesPerformanceUnderThisClause : Evidence := .unknown
  deriving Repr

def Judgment.operates (j : Judgment) (f : Review) : Guard :=
  let m := f.p.matter
  let refs := [analogyId, j.basis.source]
  if j.matter != m.key then gap "Urteil betrifft diese Zwecksetzung und genau dieses Vermächtnis" refs
  else .all [j.basis.forReview f, .check "Gericht und Urteil über die Leistungsbestimmung sind konkret bezeichnet"
      (!j.court.isEmpty && !j.id.isEmpty),
    j.adopted.byTime s!"Urteil {j.id} zur Bestimmung der Leistung ist getroffen" m.scope.asOf refs,
    j.enforceableOrOtherwiseOperative.byTime "Rechtlich erhebliche Wirkung des konkreten Urteils ist eingetreten" m.scope.asOf refs,
    match j.adopted.time, j.enforceableOrOtherwiseOperative.time with
    | some a, some e => .all [
      .check "Erbfall, Erlass und rechtliche Wirkung des Urteils bilden die belegte Reihenfolge" (m.scope.key.fall ≤ a && a ≤ e),
      j.basis.begunBefore f a]
    | _, _ => gap "Urteil und rechtlich maßgeblicher Zeitpunkt seines Wirksamwerdens sind datiert" refs,
    fact "Zuständiges Gericht hat den Inhalt genau dieser Vermächtnisleistung nach der geprüften Rechtsfolge bestimmt"
      j.legallyDeterminesPerformanceUnderThisClause refs, j.determined.known analogyId]

def Review.findings (f : Review) (c : Option Contest := none) (j : Option Judgment := none) : List (Branch String) :=
  let subject := f.p.matter.scope.subject
  let r (slug message src : String) (proof : Guard) (t : Option Tick := none) :=
    emit ("2156-" ++ slug) subject message [analogyId, src] proof t
  let asThird := match f.p.authority with | .bearer _ => false | _ => true
  [emit "2156-testator-fixes-purpose-and-assigns-equitable-determination" subject
      "Der Erblasser hat den Zweck bestimmt und für ihn die Leistungsbestimmung nach billigem Ermessen wirksam zugewiesen."
      [purposeId, objectRef] f.p.allowed,
   r "bearer-declares-performance-to-legatee" "Die Bestimmung des Beschwerten ist dem Bedachten wirksam erklärt."
      PerformanceDetermination.partyDeliverySource f.bearerDetermination (f.bearerResult.map (·.effectiveAt)),
   r "bearer-determination-binding-if-equitable" "Die erklärte Bestimmung des Beschwerten entspricht dem Maßstab des billigen Ermessens."
      PerformanceDetermination.partyBindingSource f.bearerBinding (f.bearerResult.map (·.effectiveAt)),
   r "court-determines-when-bearer-exceeded-equity" "Die Bestimmung des Beschwerten entspricht der Billigkeit nicht. Ein Urteil hat die Leistung zu bestimmen."
      PerformanceDetermination.partyJudgmentSource f.bearerUnfair,
   r "court-determines-on-delay-by-bearer" "Wegen der konkret belegten Verzögerung durch den Beschwerten ist die Leistung durch Urteil zu bestimmen."
      PerformanceDetermination.partyDelaySource (f.impeded false .delayed),
   r "unanimous-consensus-required-in-default" "Mehrere bestimmungsberechtigte Dritte müssen nach der Zweifelsregel übereinstimmen."
      PerformanceDetermination.unanimitySource f.unanimityRequired,
   r "unanimous-third-determination" "Die vollständig festgestellten Bestimmungen der Dritten stimmen inhaltlich überein."
      PerformanceDetermination.unanimitySource f.consensus (f.thirdResult.map (·.effectiveAt)),
   r "average-of-different-sums-in-default" (s!"Die als Summe bestimmte Leistung ergibt sich im konkreten Zweifelsfall aus dem Durchschnitt: {(f.mean.map (·.render)).getD "offen"}.")
      PerformanceDetermination.averageSource f.averageApplies (f.thirdResult.map (·.effectiveAt)),
   r "third-choice-passes-manifest-unfairness-test" (s!"Der ermittelte Leistungsinhalt ({(f.thirdResult.map (·.value.description)).getD "offen"}) ist nach dem geprüften Befund nicht offenbar unbillig.")
      PerformanceDetermination.manifestSource f.thirdPassesManifestThreshold (f.thirdResult.map (·.effectiveAt)),
   r "court-determines-on-manifest-unfairness-by-third" "Die Drittbestimmung ist offenbar unbillig und deshalb unverbindlich. Die Leistung ist durch Urteil zu bestimmen."
      PerformanceDetermination.thirdReplacementSource f.thirdManifestlyUnfair] ++
  (if asThird then (f.file.relevant f.p).map (fun d =>
    emit "2156-third-declares-to-bearer-or-legatee" (subject ++ " · " ++ d.signature)
      "Die Erklärung des eingesetzten Dritten ist dem Beschwerten oder Bedachten rechtlich zugegangen."
      [analogyId, PerformanceDetermination.thirdDeliverySource] (d.declared f.p true) ((d.notice.stamp f.p.matter).map (·.time))) else []) ++
  Impediment.all.map (fun why =>
    r ("court-determines-when-third-" ++ why.id)
      (why.describe ++ ". Gerichtliches Urteil ist für die Leistung vorgesehen.")
      PerformanceDetermination.thirdLapseSource (f.impeded true why)) ++
  c.elim [] (fun challenge =>
    [r "eligible-contest-of-specific-third-determination" "Für die Anfechtung genau dieser Drittbestimmung ist ein gesetzlich eröffneter Grund eines Beteiligten festgestellt."
      PerformanceDetermination.avoidGroundSource (challenge.eligible f),
     r "contested-to-opposing-participant" "Die auf genau diese Drittbestimmung gerichtete Erklärung ist dem anderen Beteiligten zugegangen."
      PerformanceDetermination.oppositionSource (challenge.addressed f) ((challenge.notice.stamp f.p.matter).map (·.time)),
     r "effective-contest-of-specified-third-determination" "Die Anfechtung richtet sich gegen den anderen Beteiligten und wahrt Unverzüglichkeit und Ausschlussgrenze."
      PerformanceDetermination.promptSource (challenge.effective f) ((challenge.notice.stamp f.p.matter).map (·.time)),
     r "contest-barred-after-absolute-period" "Die rechtlich ermittelte Dreißigjahresgrenze schließt die konkrete Anfechtung aus."
      PerformanceDetermination.limitSource (challenge.absolutelyExcluded f) ((challenge.notice.stamp f.p.matter).map (·.time))]) ++
  j.elim [] (fun result => [r "court-judgment-specifies-performance" (s!"Gerichtliches Urteil bestimmt die Leistung: {(ResultContent.determined result.determined).description}.")
    result.basis.source (result.operates f) result.enforceableOrOtherwiseOperative.time])

namespace Examples

open TestamentaryLegacyChoice.Examples (matter assigned coverage notice)

def forPurpose (id : String) : Matter := matter id .purpose

def basic (m : Matter) (who : Authority) : Purpose :=
  ⟨m, "Nora", "Zugang zur restauratorischen Ausbildung ermöglichen", .yes, .yes, who, .byEquity⟩

def determination (p : Purpose) (actor recipient id : String) (value : Content) (issue receipt : Tick) :
    Determination :=
  ⟨p.matter.key, ⟨id, Observed.at issue, .yes, none⟩, value, .yes,
    notice p.matter (id ++ " Erklärung") actor recipient issue receipt⟩

def material (p : Purpose) (target : String) (equity : Equity) : EquityReview :=
  ⟨p.matter.key, target, p.purpose, p.matter.scope.asOf, equity⟩

def byBearer (id : String) (equity : Equity := .fair) : Review :=
  let m := forPurpose id
  let p := basic m (.bearer (assigned m m.burden.holder))
  let act := determination p p.bearer p.legatee "Bestimmung B" (.terms "Ausbildungsplatz und Kursmaterial besorgen") 45 48
  ⟨p, ⟨m.key, [act], [coverage m p.bearer]⟩, none, some (material p act.signature equity), [], .yes⟩

def byThird (id : String) (equity : Equity := .fair) : Review :=
  let m := forPurpose id
  let p := basic m (.thirdPersons [assigned m "Ruth"])
  let act := determination p "Ruth" p.bearer "Bestimmung D" (.terms "Kursgebühr übernehmen") 45 48
  ⟨p, ⟨m.key, [act], [coverage m "Ruth"]⟩, none, some (material p act.signature equity), [], .yes⟩

def multiple (id : String) (first second : Content) : Review :=
  let m := forPurpose id
  let p := basic m (.thirdPersons [assigned m "Ruth", assigned m "Mika"])
  let a := determination p "Ruth" p.bearer "Bestimmung R" first 45 48
  let b := determination p "Mika" p.legatee "Bestimmung M" second 53 56
  let collective : Collective := ⟨m.key, "Gruppenbestimmung GM", .yes, .yes, .yes,
    .lastDetermined, Observed.at 53, .yes⟩
  ⟨p, ⟨m.key, [a, b], [coverage m "Ruth", coverage m "Mika"]⟩, some collective,
    some (material p collective.id .fair), [], .yes⟩

def impediment (r : Review) (person : String) (kind : Impediment) (time : Tick := 59) : Obstacle :=
  ⟨r.p.matter.key, person, kind, Observed.at time, .yes, .yes⟩

def withoutActs (f : Review) : Review := {f with file := {f.file with claims := []}}

def contest (r : Review) (issuer : String := "Nora") (target : String := "Karla")
    (access : Tick := 68) (reason : ChallengeReason := .mistake) : Contest :=
  let m := r.p.matter
  ⟨m.key, "Bestimmung D", notice m "Anfechtung A" issuer target 65 access, reason, .yes, Observed.at 60, .yes, .unknown, .yes,
    some ⟨m.key, "Bestimmung D", 45, 80, .yes⟩⟩

def judgment (r : Review) (basis : Basis) (issued : Tick := 72) (effective : Tick := 74) : Judgment :=
  ⟨r.p.matter.key, "Zuständiges Gericht", "Urteil J", basis, Observed.at issued, Observed.at effective,
    .terms "Fortbildung und Teilnahmegebühr entsprechend dem Erblasserzweck", .yes⟩

private def row (r : Review) (description : String) (attack : Option Contest := none) (result : Option Judgment := none) : PackageCase :=
  let limits := ["Das Verfahren verwendet bezeugte Rechtsbefunde für Billigkeit, Fristen, Bestimmungszeit und Gerichtswirkung. §§ 316 und 319 Abs. 2 setzen Konstellationen außerhalb des reinen §-2156-Falls voraus."]
  ({r.p.matter.scope.gift.will.review with description := description} : TestamentaryDesignations.Evaluation).toCase
    (r.findings attack result) limits

def cases : List PackageCase := [
  row (byBearer "V2156-beschwerte-bestimmt-billig")
    "Ada legt den Ausbildungszweck fest. Karla bestimmt eine dem Zweck nach billigem Ermessen entsprechende Leistung und erklärt sie Nora.",
  let a := byBearer "V2156-eigene-unbillige-bestimmung-und-urteil" .unfair
  row a "Die Bestimmung der Beschwerten ist unbillig. Das danach wirksam gewordene Urteil bestimmt die Leistung für genau diese Zuwendung."
    none (some (judgment a .bearerUnfair)),
  let a := withoutActs (byBearer "V2156-beschwerte-verzoegert")
  row {a with obstacles := [impediment a a.p.bearer .delayed]}
    "Die Beschwerte verzögert die Leistungsbestimmung rechtlich erheblich. Der zugeordnete Bestimmungsverlauf ist vollständig erhoben.",
  row (byThird "V2156-dritte-nicht-offenbar-unbillig" .unfair)
    "Ruths Bestimmung wird gegenüber der Beschwerten wirksam erklärt. Die Beurteilung stellt unbillige, aber keine offenbar unbilligen Umstände fest.",
  row (byThird "V2156-dritte-offenbar-unbillig" .manifestlyUnfair)
    "Ruth bestimmt eine offenbar unbillige Leistung. Ein Gerichtsurteil ist noch nicht ergangen.",
  let a := byThird "V2156-ungeklaerter-zweck-der-erblasserin"
  row {a with p := {a.p with purposeFixedByTestator := .unknown}}
    "Die Urheberschaft der Zweckfestlegung ist ungeklärt. Die frühere Erklärung allein beweist den gesetzlichen Bestimmungsweg nicht.",
  let a := byThird "V2156-freies-belieben-fremder-zuschnitt"
  row {a with p := {a.p with standard := .freeDiscretion}}
    "Ada überlässt die Leistung dem freien Belieben einer Dritten. Der für § 2156 erforderliche Maßstab ist ausgeschlossen.",
  let a := withoutActs (byThird "V2156-dritte-weigert-sich")
  row {a with obstacles := [impediment a "Ruth" .unwilling]}
    "Ruth weigert sich, die Bestimmung zu treffen. Die ausdrücklich geprüfte Akte enthält keine rechtzeitig wirksame Bestimmung.",
  let a := withoutActs (byThird "V2156-dritter-nicht-in-der-lage")
  row {a with obstacles := [impediment a "Ruth" .unable]}
    "Ruth kann die nach billigem Ermessen gesetzte Bestimmung nicht treffen. Eine vorher maßgebliche Erklärung fehlt nach vollständiger Akte.",
  let a := withoutActs (byThird "V2156-dritte-verzoegerung")
  row {a with obstacles := [impediment a "Ruth" .delayed]}
    "Ruth verzögert die Bestimmung im rechtlich maßgeblichen Umfang. Die Voraussetzungen des gerichtlichen Ersatzwegs sind geprüft.",
  let a := withoutActs (byThird "V2156-hindernis-fremde-bestimmungsperson")
  row {a with obstacles := [impediment a "Luc" .unable]}
    "Luc ist zur Bestimmung nicht eingesetzt. Sein Unvermögen trägt hier keine gerichtliche Ersatzbestimmung.",
  row (multiple "V2156-gemeinsame-uebereinstimmende-bestimmung" (.terms "Ausbildungskosten 100") (.terms "Ausbildungskosten 100"))
    "Ruth und Mika sind zur gemeinsamen Bestimmung eingesetzt. Beide erklären denselben Leistungsinhalt rechtlich wirksam, eine Person gegenüber Karla und eine gegenüber Nora.",
  row (multiple "V2156-durchschnitt-bei-verschiedenen-summen" (.sum 100 "EUR") (.sum 302 "EUR"))
    "Die zu bestimmende Leistung ist als Summe bezeichnet. Beide erklären verschiedene Summen in derselben Währung.",
  row (multiple "V2156-unvergleichbare-einheiten" (.sum 100 "EUR") (.sum 302 "USD"))
    "Die berufenen Dritten benennen verschiedene Einheiten. Ein gemeinsamer Durchschnitt ist für diese Akte nicht bestimmt.",
  let a := byThird "V2156-anfechtung-richtige-gegnerin"
  row a "Nora ficht Ruths Bestimmung wegen konkret belegten Irrtums gegenüber Karla rechtzeitig an."
    (some (contest a)),
  let a := byThird "V2156-anfechtung-dritte-falsche-gegnerin"
  row a "Nora ficht Ruths Bestimmung gegenüber Ruth selbst an. Die Anfechtung gegenüber Karla fehlt."
    (some (contest a "Nora" "Ruth")),
  let a := byThird "V2156-anfechtung-nach-absoluter-grenze"
  row a "Die Erklärung geht Karla am ersten ausgeschlossenen Zeitpunkt t=80 zu. Dreißigjahresgrenze und Ausgangsbestimmung sind rechtlich zugeordnet."
    (some (contest a "Nora" "Karla" 80)),
  let a := byThird "V2156-kenntniszeitpunkt-zu-anfechtung-offen"
  let c := contest a
  row a "Die richtige Anfechtungsgegnerin erhält die Erklärung. Die zeitliche Bewertung seit Kenntnis vom Irrtum ist offen."
    (some {c with knowledge := {}})]

theorem statutory_scope_depends_on_testators_purpose_and_equity :
    let f := byBearer "Beweis §2156 Zweck und Umfang"
    let uncertain := {f.p with purposeFixedByTestator := .unknown}
    let free := {f.p with standard := .freeDiscretion}
    f.p.allowed.established = true ∧ uncertain.allowed.established = false ∧
    uncertain.allowed.established false = false ∧ free.allowed.established false = true := by decide

theorem bearer_and_third_apply_different_equity_thresholds :
    let f := byBearer "Beweis Billigkeit Beschwerte" .unfair
    let g := byThird "Beweis Billigkeit Dritter" .unfair
    let h := byThird "Beweis offenbare Unbilligkeit" .manifestlyUnfair
    f.bearerUnfair.established = true ∧ f.bearerBinding.established false = true ∧
    g.thirdPassesManifestThreshold.established = true ∧ g.thirdManifestlyUnfair.established false = true ∧
    h.thirdManifestlyUnfair.established = true ∧ h.thirdPassesManifestThreshold.established false = true := by decide

theorem average_and_consensus_depend_on_complete_comparable_record :
    let f := multiple "Beweis Verschiedene Summen" (.sum 100 "EUR") (.sum 302 "EUR")
    let g := multiple "Beweis Unterschiedliche Einheiten" (.sum 100 "EUR") (.sum 302 "USD")
    let h := multiple "Beweis Übereinstimmung" (.terms "A") (.terms "A")
    let openTask := {f with collective := f.collective.map (fun (c : Collective) => {c with sumItselfAssigned := .unknown})}
    f.averageApplies.established = true ∧ (f.mean.map (·.render)) = some "402/2 EUR" ∧
    f.consensus.established false = true ∧ g.averageApplies.established false = true ∧
    h.consensus.established = true ∧ h.averageApplies.established false = true ∧
    openTask.averageApplies.established = false ∧ openTask.averageApplies.established false = false := by decide

theorem obstacles_and_later_replacement_judgment_need_exact_identity_and_order :
    let r := withoutActs (byThird "Beweis Ausfall Dritter")
    let ready := {r with obstacles := [impediment r "Ruth" .unwilling]}
    let different := {r with obstacles := [impediment r "Fremder" .unwilling]}
    let unable := {r with obstacles := [impediment r "Ruth" .unable]}
    let delayed := {r with obstacles := [impediment r "Ruth" .delayed]}
    let valid := judgment ready (.thirdObstacle .unwilling)
    let premature := judgment ready (.thirdObstacle .unwilling) 57 76
    let p := byBearer "Beweis Unbilligkeit und Gericht" .unfair
    (ready.impeded true .unwilling).established = true ∧
    (different.impeded true .unwilling).established false = true ∧
    (unable.impeded true .unable).established = true ∧ (delayed.impeded true .delayed).established = true ∧
    (valid.operates ready).established = true ∧ (premature.operates ready).established false = true ∧
    ((judgment p .bearerUnfair).operates p).established = true := by decide

theorem contest_targets_same_determination_opposing_party_and_absolute_limit :
    let f := byThird "Beweis Anfechtung Drittbestimmung"
    let success := contest f
    let late := contest f "Nora" "Karla" 80
    let wrong := contest f "Nora" "Ruth"
    let cap := {success with upperLimit := success.upperLimit.map (fun (x : ContestWindow) => {x with determinedAt := 48})}
    (success.effective f).established = true ∧ (wrong.effective f).established false = true ∧
    (late.absolutelyExcluded f).established = true ∧ (late.effective f).established false = true ∧
    (cap.effective f).established = false ∧ (cap.effective f).established false = false := by decide

theorem qualified_late_compliance_and_unrelated_obstacles_are_differentiated :
    let f := byBearer "Beweis Bereits rechtzeitig festgestellt"
    let contradictory := {f with obstacles := [impediment f f.p.bearer .delayed]}
    let earlierDelay := {f with obstacles := [impediment f f.p.bearer .delayed 46]}
    (contradictory.impeded false .delayed).established = false ∧
    (contradictory.impeded false .delayed).established false = false ∧
    (earlierDelay.impeded false .delayed).established = true := by decide

end Examples

def package : Package :=
  ⟨"testamentary-purpose-legacy", "BGB § 2156 · Zweckvermächtnis und billige Leistungsbestimmung", Examples.cases⟩

end GermanLegalLean.BGB.TestamentaryPurposeLegacy
