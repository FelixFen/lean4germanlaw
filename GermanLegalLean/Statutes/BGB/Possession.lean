import GermanLegalLean.Statutes.BGB.AvoidanceGrounds

namespace GermanLegalLean.BGB.Possession

open Std.Time
open AvoidanceGrounds (Moment Observation EndSetting endDay withinEnd afterEnd)

def acquireControlSource := "bgb.854.1.1.actual-control"
def acquireAgreementSource := "bgb.854.2.1.agreement-and-capacity"
def servantSource := "bgb.855.1.possession-servant"
def endSource := "bgb.856.1.1.relinquishment-or-loss"
def temporarySource := "bgb.856.2.1.temporary-obstacle"
def heirSource := "bgb.857.1.heir-possession"
def unauthorizedSource := "bgb.858.1.1.unauthorized-interference"
def defectSource := "bgb.858.2.1.defective-possession"
def successorSource := "bgb.858.2.2.successor-deference"
def defenseSource := "bgb.859.1.1.defensive-power"
def movableSource := "bgb.859.2.1.movable-recovery"
def landSource := "bgb.859.3.1.land-recovery"
def successorPowerSource := "bgb.859.4.1.successor-powers"
def servantPowerSource := "bgb.860.1.servant-powers"
def restitutionSource := "bgb.861.1.1.possession-restoration"
def restitutionBarSource := "bgb.861.2.1.claimant-recent-defect"
def removalSource := "bgb.862.1.1.removal"
def injunctionSource := "bgb.862.1.2.injunction"
def disturbanceBarSource := "bgb.862.2.1.claimant-recent-defect"
def objectionSource := "bgb.863.1.restricted-objection"
def lapseSource := "bgb.864.1.1.lapse-and-suit"
def titleJudgmentSource := "bgb.864.2.1.final-title-judgment"

private def finding (id : String) (sources : List String) (subject outcome : String)
    (guard : Guard) (event : Option Moment := none) : Branch String :=
  ⟨id, sources, subject, outcome, guard, event.bind Moment.tick?⟩

private def differentPeople (first second : String) : Guard :=
  .check "Beteiligte sind bezeichnet und verschiedene Personen"
    (!first.isEmpty && !second.isEmpty && first != second)

private def strictBefore (first second : Moment) : Bool := !second.noLaterThan first

inductive ThingKind where
  | movable | land | other | unknown | disputed
  deriving BEq, Repr

structure Thing where
  id : String
  kind : ThingKind := .unknown
  deriving Repr

def Thing.identified (thing : Thing) : Guard := .check "Sache ist konkret bezeichnet" !thing.id.isEmpty

def Thing.isKind (thing : Thing) (expected : ThingKind) (source : String) : Guard :=
  let label := if expected == .land then "Die bezeichnete Sache ist ein Grundstück"
    else "Die bezeichnete Sache ist beweglich"
  .fact label (match thing.kind with
    | .unknown => .unknown | .disputed => .disputed
    | known => if known == expected then .yes else .no) [source]

structure ControlAcquisition where
  thing : Thing
  acquirer : String
  asOf : Moment
  acquisition : Observation := .unknown
  actualControlObtained : Evidence := .unknown
  solelyActingAsPossessionServant : Evidence := .unknown
  deriving Repr

def controlAcquisitionRule (f : ControlAcquisition) : Branch String :=
  finding "possession-actual-acquisition" [acquireControlSource] f.thing.id
    s!"{f.acquirer} erwarb Besitz durch Erlangung der tatsächlichen Gewalt über die Sache."
    (.all [f.thing.identified, .check "Besitzerwerber ist bezeichnet" !f.acquirer.isEmpty,
      f.acquisition.seen f.asOf "Erwerbsvorgang" [acquireControlSource],
      .fact "Tatsächliche Gewalt über diese Sache erlangt" f.actualControlObtained [acquireControlSource],
      .deny (.fact "Die tatsächliche Gewalt wird allein in der Rolle eines Besitzdieners ausgeübt"
        f.solelyActingAsPossessionServant [servantSource])])
    f.acquisition.when?

structure AgreementAcquisition where
  thing : Thing
  predecessor : String
  acquirer : String
  asOf : Moment
  agreement : Observation := .unknown
  previousPossession : Evidence := .unknown
  agreementOnTransfer : Evidence := .unknown
  acquirerAbleToExerciseControl : Evidence := .unknown
  solelyActingAsPossessionServant : Evidence := .unknown
  deriving Repr

def agreementAcquisitionRule (f : AgreementAcquisition) : Branch String :=
  finding "possession-agreement-acquisition" [acquireAgreementSource] f.thing.id
    s!"{f.acquirer} erwarb Besitz durch Einigung mit {f.predecessor} und Fähigkeit, die Gewalt auszuüben."
    (.all [f.thing.identified, differentPeople f.predecessor f.acquirer,
      f.agreement.seen f.asOf "Einigung über den Besitzerwerb" [acquireAgreementSource],
      .fact "Bisherige Person war Besitzer dieser Sache" f.previousPossession [acquireAgreementSource],
      .fact "Bisheriger Besitzer und Erwerber sind sich über den Besitzübergang einig"
        f.agreementOnTransfer [acquireAgreementSource],
      .fact "Erwerber konnte zum maßgeblichen Zeitpunkt die tatsächliche Gewalt über die Sache ausüben"
        f.acquirerAbleToExerciseControl [acquireAgreementSource],
      .deny (.fact "Erwerber soll die Gewalt allein als Besitzdiener ausüben"
        f.solelyActingAsPossessionServant [servantSource])]) f.agreement.when?

inductive ServiceRelationship where
  | household | business | similar | outside | unknown | disputed
  deriving Repr

structure ServantFacts where
  thing : Thing
  principal : String
  servant : String
  asOf : Moment
  phase : Observation := .unknown
  relationship : ServiceRelationship := .unknown
  actualControlForPrincipal : Evidence := .unknown
  mustObeyInstructionsForThing : Evidence := .unknown
  deriving Repr

def ServantFacts.guard (f : ServantFacts) : Guard :=
  let covered := match f.relationship with
    | .household | .business | .similar => .yes
    | .outside => .no
    | .unknown => .unknown
    | .disputed => .disputed
  .all [f.thing.identified, differentPeople f.principal f.servant,
    f.phase.seen f.asOf "Besitzdienerverhältnis am maßgeblichen Zeitpunkt" [servantSource],
    .fact "Haushalt, Erwerbsgeschäft oder ähnliches Verhältnis" covered [servantSource],
    .fact s!"{f.servant} übt die tatsächliche Gewalt in diesem Verhältnis für {f.principal} aus"
      f.actualControlForPrincipal [servantSource],
    .fact "Pflicht, den diese Sache betreffenden Weisungen zu folgen"
      f.mustObeyInstructionsForThing [servantSource]]

def servantPossessionRule (f : ServantFacts) : Branch String :=
  finding "possession-servant-attribution" [servantSource] f.thing.id
    s!"In diesem Verhältnis ist allein {f.principal} Besitzer. {f.servant} übt die Gewalt als Besitzdiener aus."
    f.guard f.phase.when?

def sameControlThroughServant (a : ControlAcquisition) (s : ServantFacts) : Guard :=
  let sameTime := match a.acquisition.when?, s.phase.when? with
    | some acquisition, some phase =>
      .check "Die Besitzdienerstellung betrifft denselben zeitlichen Erwerbsvorgang"
        (acquisition.noLaterThan phase && phase.noLaterThan acquisition)
    | _, _ => .fact "Zeitliche Identität des Besitzdienerverhältnisses zum Erwerbsvorgang" .unknown [servantSource]
  .all [s.guard, .check "Tatsächliche Gewalt in beiden Bewertungen betrifft dieselbe Sache und Person"
    (a.thing.id == s.thing.id && a.acquirer == s.servant), sameTime]

def controlAcquisitionWithServantRule (a : ControlAcquisition) (s : ServantFacts) : Branch String :=
  let acquisition := controlAcquisitionRule a
  { acquisition with
    sources := [acquireControlSource, servantSource]
    guard := .all [acquisition.guard, .deny (sameControlThroughServant a s)] }

inductive ControlChange where
  | relinquished | otherwiseLost | temporaryImpediment | other | unknown | disputed
  deriving Repr

structure ControlEnd where
  thing : Thing
  holder : String
  asOf : Moment
  event : Observation := .unknown
  heldImmediatelyBefore : Evidence := .unknown
  change : ControlChange := .unknown
  deriving Repr

def ControlEnd.base (f : ControlEnd) (source : String) : Guard := .all [f.thing.identified,
  .check "Bisheriger Besitzer ist bezeichnet" !f.holder.isEmpty,
  .fact "Die Person besaß die Sache zuvor" f.heldImmediatelyBefore [source],
  f.event.seen f.asOf "Ereignis der Besitzlage" [source]]

def endOfPossessionRule (f : ControlEnd) : Branch String :=
  let lost := match f.change with
    | .relinquished | .otherwiseLost => .yes
    | .temporaryImpediment | .other => .no
    | .unknown => .unknown
    | .disputed => .disputed
  finding "possession-control-ended" [endSource] f.thing.id
    s!"Der Besitz von {f.holder} endet durch Aufgabe oder anderweitigen Verlust der tatsächlichen Gewalt."
    (.all [f.base endSource, .fact "Tatsächliche Gewalt wurde aufgegeben oder anderweitig verloren" lost [endSource]])
    f.event.when?

def temporaryImpedimentRule (f : ControlEnd) : Branch String :=
  let temporary := match f.change with
    | .temporaryImpediment => .yes
    | .unknown => .unknown
    | .disputed => .disputed
    | _ => .no
  finding "possession-temporary-obstacle" [temporarySource] f.thing.id
    s!"{f.holder} behält den Besitz bei der ihrer Natur nach vorübergehenden Verhinderung."
    (.all [f.base temporarySource,
      .fact "Nur vorübergehende Verhinderung der Ausübung der tatsächlichen Gewalt" temporary [temporarySource]])
    f.event.when?

structure InheritanceFacts where
  thing : Thing
  decedent : String
  heir : String
  asOf : Moment
  succession : Observation := .unknown
  possessionAtSuccession : Evidence := .unknown
  establishedHeir : Evidence := .unknown
  deriving Repr

def inheritedPossessionRule (f : InheritanceFacts) : Branch String :=
  finding "possession-inheritance" [heirSource] f.thing.id
    s!"Der Besitz des Erblassers {f.decedent} geht auf den Erben {f.heir} über."
    (.all [f.thing.identified, differentPeople f.decedent f.heir,
      f.succession.seen f.asOf "Erbfall" [heirSource],
      .fact "Erblasser besaß diese Sache beim Erbfall" f.possessionAtSuccession [heirSource],
      .fact "Die bezeichnete Person ist Erbe" f.establishedHeir [heirSource]]) f.succession.when?

inductive InterferenceKind where
  | deprivation | disturbance | outside | unknown | disputed
  deriving BEq, Repr

structure Interference where
  thing : Thing
  holder : String
  actor : String
  asOf : Moment
  event : Observation := .unknown
  kind : InterferenceKind := .unknown
  holderPossessedBefore : Evidence := .unknown
  holderConsented : Evidence := .unknown
  lawPermitsAction : Evidence := .unknown
  actorAcquiredByInterference : Evidence := .unknown
  deriving Repr

def Interference.isKind (f : Interference) (expected : InterferenceKind) (sources : List String) : Guard :=
  let label := if expected == .deprivation then "Angriff entzog den Besitz" else "Angriff störte den Besitz"
  .fact label (match f.kind with
    | .unknown => .unknown | .disputed => .disputed
    | classification => if classification == expected then .yes else .no) sources

def unauthorizedGuard (f : Interference) : Guard := .all [f.thing.identified, differentPeople f.holder f.actor,
  f.event.seen f.asOf "Besitzentziehung oder Besitzstörung" [unauthorizedSource],
  .fact "Die betroffene Person war zuvor Besitzer der Sache" f.holderPossessedBefore [unauthorizedSource],
  .any [f.isKind .deprivation [unauthorizedSource], f.isKind .disturbance [unauthorizedSource]],
  .deny (.fact "Entziehung oder Störung entsprach dem Willen des Besitzers"
    f.holderConsented [unauthorizedSource]),
  .deny (.fact "Das Gesetz gestattete gerade die Entziehung oder Störung"
    f.lawPermitsAction [unauthorizedSource])]

def unauthorizedRule (f : Interference) : Branch String :=
  finding "possession-unauthorized-interference" [unauthorizedSource] f.thing.id
    s!"Die bezeichnete Besitzbeeinträchtigung durch {f.actor} ist verbotene Eigenmacht."
    (unauthorizedGuard f) f.event.when?

def originalDefectGuard (f : Interference) : Guard := .all [unauthorizedGuard f,
  .fact "Täter erlangte durch gerade diese verbotene Eigenmacht Besitz"
    f.actorAcquiredByInterference [defectSource]]

def originalDefectRule (f : Interference) : Branch String :=
  finding "possession-original-defect" [unauthorizedSource, defectSource] f.thing.id
    s!"Der durch verbotene Eigenmacht erlangte Besitz von {f.actor} ist gegenüber {f.holder} fehlerhaft."
    (originalDefectGuard f) f.event.when?

structure SuccessorFacts where
  person : String
  acquisition : Observation := .unknown
  acquiredFromActor : Evidence := .unknown
  isHeirOfActor : Evidence := .unknown
  knewDefectWhenAcquiring : Evidence := .unknown
  deriving Repr

private def successive (earlier later : Observation) : Guard :=
  match earlier, later with
  | .occurred first, .occurred second =>
    .check "Nachfolgeereignis ist zeitlich nach dem Ausgangsereignis eingeordnet" (strictBefore first second)
  | _, _ => .fact "Reihenfolge der bezeichneten Ereignisse" .unknown

def successorDefectGuard (f : Interference) (s : SuccessorFacts) : Guard := .all [
  originalDefectGuard f, differentPeople f.actor s.person, differentPeople f.holder s.person,
  s.acquisition.seen f.asOf "Erwerb des Nachfolgebesitzes" [successorSource],
  successive f.event s.acquisition,
  .fact "Konkreter Nachfolger erwarb den Besitz vom bezeichneten Vorgänger"
    s.acquiredFromActor [successorSource],
  .any [.fact "Nachfolger ist Erbe des bezeichneten Besitzers" s.isHeirOfActor [successorSource],
    .fact "Nachfolger kannte die Fehlerhaftigkeit seines Vorgängers schon beim Besitzerwerb"
      s.knewDefectWhenAcquiring [successorSource]]]

def successorDefectRule (f : Interference) (s : SuccessorFacts) : Branch String :=
  finding "possession-successor-defect" [successorSource] f.thing.id
    s!"{s.person} muss sich die Fehlerhaftigkeit des Vorgängerbesitzes gegenüber {f.holder} zurechnen lassen."
    (successorDefectGuard f s) s.acquisition.when?

inductive Opponent where
  | perpetrator | successor (facts : SuccessorFacts)
  deriving Repr

def Opponent.person (opponent : Opponent) (f : Interference) : String :=
  match opponent with | .perpetrator => f.actor | .successor s => s.person

def Opponent.defect (opponent : Opponent) (f : Interference) : Guard :=
  match opponent with
  | .perpetrator => originalDefectGuard f
  | .successor s => successorDefectGuard f s

/-- Bereits festgestellte Rechtsmerkmale der abstrakten Befugnisprüfung.
    Die Fallakte enthält ausschließlich Zustände, Rollen und Zeitbezüge. -/
structure PowerFacts where
  incident : Interference
  opponent : Opponent := .perpetrator
  phase : Observation := .unknown
  stillPossessedAtPhase : Evidence := .unknown
  interferenceOngoingAtPhase : Evidence := .unknown
  freshEncounter : Evidence := .unknown
  freshPursuit : Evidence := .unknown
  immediatelyAfterDeprivation : Evidence := .unknown
  deriving Repr

def PowerFacts.timing (f : PowerFacts) : Guard :=
  let chronology := match f.incident.event.when?, f.phase.when? with
    | some start, some time => .check "Rechtlich geprüfte Phase liegt bei oder nach der Besitzbeeinträchtigung"
        (start.noLaterThan time)
    | _, _ => .fact "Zeitlicher Zusammenhang mit der Besitzbeeinträchtigung" .unknown
  let opponentChronology := match f.opponent with
    | .perpetrator => .top
    | .successor successor =>
      match successor.acquisition.when?, f.phase.when? with
      | some start, some time => .check "Nachfolger besaß bereits in der geprüften Phase"
          (start.noLaterThan time)
      | _, _ => .fact "Zeitliche Einordnung des Nachfolgebesitzes" .unknown [successorPowerSource]
  .all [f.phase.seen f.incident.asOf "Rechtlich geprüfte Phase", chronology, opponentChronology]

def PowerFacts.base (f : PowerFacts) : Guard :=
  let counterpart := match f.opponent with
    | .perpetrator => unauthorizedGuard f.incident
    | .successor s => successorDefectGuard f.incident s
  .all [counterpart, f.timing]

inductive PowerKind where
  | defensive | movableRecovery | landRecovery
  deriving Repr

def PowerKind.source : PowerKind → String
  | .defensive => defenseSource
  | .movableRecovery => movableSource
  | .landRecovery => landSource

def PowerKind.label : PowerKind → String
  | .defensive => "Besitzwehr nach § 859 Abs. 1"
  | .movableRecovery => "Besitzkehr an beweglicher Sache nach § 859 Abs. 2"
  | .landRecovery => "Besitzkehr am Grundstück nach § 859 Abs. 3"

def powerGuard (f : PowerFacts) (kind : PowerKind) : Guard :=
  let material := match kind with
    | .defensive => Guard.all [
      .fact "Der Besitzer hatte in der geprüften Phase noch Besitz" f.stillPossessedAtPhase [defenseSource],
      .fact "Besitzbeeinträchtigung dauerte in der geprüften Phase an"
        f.interferenceOngoingAtPhase [defenseSource]]
    | .movableRecovery => Guard.all [f.incident.isKind .deprivation [movableSource],
      f.incident.thing.isKind .movable movableSource,
      .any [.fact "Gesetzliches Merkmal des Betroffenseins auf frischer Tat ist belegt"
          f.freshEncounter [movableSource],
        .fact "Gesetzliches Merkmal des Verfolgtseins auf frischer Tat ist belegt"
          f.freshPursuit [movableSource]]]
    | .landRecovery => Guard.all [f.incident.isKind .deprivation [landSource],
      f.incident.thing.isKind .land landSource,
      .fact "Geprüfte Phase ist rechtlich als sofort nach der Besitzentziehung einzuordnen"
        f.immediatelyAfterDeprivation [landSource]]
  .all [f.base, material]

def powerRule (f : PowerFacts) (kind : PowerKind) : Branch String :=
  let sources := match f.opponent with
    | .perpetrator => [kind.source]
    | .successor _ => [kind.source, successorPowerSource, successorSource]
  finding s!"possession-power-{reprStr kind}" sources f.incident.thing.id
    s!"Tatbestand der Befugnis von {f.incident.holder} zur {kind.label} im Verhältnis zu {f.opponent.person f.incident} belegt."
    (powerGuard f kind) f.phase.when?

def servantPowerRule (f : PowerFacts) (kind : PowerKind) (servant : ServantFacts)
    (roleRelevantForIncident : Evidence) : Branch String :=
  let phaseRelation := match servant.phase.when?, f.phase.when? with
    | some roleTime, some examined => .check "Besitzdienerstellung liegt zeitlich spätestens in der geprüften Phase vor"
        (roleTime.noLaterThan examined)
    | _, _ => .fact "Zeitliche Zuordnung der Besitzdienerstellung zur geprüften Phase" .unknown [servantPowerSource]
  finding "possession-servant-power" [servantPowerSource, servantSource, kind.source] f.incident.thing.id
    s!"{servant.servant} ist im Besitzdienerverhältnis zur Ausübung der für den Besitzer belegten Befugnis berechtigt."
    (.all [powerGuard f kind, servant.guard, phaseRelation,
      .check "Besitzdienerstellung bezieht sich auf dieselbe Sache und denselben Besitzer"
        (servant.thing.id == f.incident.thing.id && servant.principal == f.incident.holder),
      .fact "Besitzdienerstellung ist für die bezeichnete Beeinträchtigung einschlägig"
        roleRelevantForIncident [servantPowerSource]]) f.phase.when?

inductive DefectRelation where
  | currentOpponent | opponentPredecessor | anotherPerson | unknown | disputed
  deriving Repr

structure PriorPossession where
  defectRelation : DefectRelation := .unknown
  faultyAgainstThisPerson : Evidence := .unknown
  acquired : Observation := .unknown
  lowerBoundary : Option Moment := none
  lowerBoundaryIncluded : Bool := true
  lowerBoundaryLegallyEstablished : Evidence := .unknown
  deriving Repr

/-- Untergrenze und Einschluss ihres Grenzzeitpunkts betreffen den rechtlich
    bestimmten rückwärts gerichteten Zeitraum vor der Beeinträchtigung. -/
def precedingYearGuard (f : Interference) (p : PriorPossession) (source : String) : Guard :=
  match p.acquired, f.event, p.lowerBoundary with
  | .absent, _, _ => .fact "Besitzerwerb des Anspruchstellers im maßgeblichen letzten Jahr" .no [source]
  | .disputed, _, _ | _, .disputed, _ => .fact "Zeitlicher Bezug des eigenen Besitzerwerbs" .disputed [source]
  | .occurred acq, .occurred interference, some start =>
    let evidence := p.lowerBoundaryLegallyEstablished
    if evidence == .yes && strictBefore start interference then
      .all [.fact s!"Maßgeblicher Beginn des letzten Jahres am {start.display}" .yes [source],
        .fact s!"Der Anspruchsteller erlangte Besitz am {acq.display}" .yes [source],
        .check "Erwerb liegt im rechtlich bestimmten letzten Jahr vor der Beeinträchtigung"
          ((if p.lowerBoundaryIncluded then start.noLaterThan acq else strictBefore start acq) &&
            strictBefore acq interference)]
    else .fact "Rechtlich maßgebliche Grenze für das letzte Jahr vor der Beeinträchtigung"
      (if evidence == .disputed then .disputed else .unknown) [source]
  | _, _, _ => .fact "Zeitlicher Bezug des eigenen Besitzerwerbs im letzten Jahr" .unknown [source]

def recentDefectGuard (f : Interference) (p : PriorPossession) (source : String) : Guard :=
  let relation := match p.defectRelation with
    | .currentOpponent | .opponentPredecessor => .yes
    | .anotherPerson => .no
    | .unknown => .unknown
    | .disputed => .disputed
  .all [.fact "Eigene Fehlerhaftigkeit betrifft den aktuellen Gegner oder dessen Rechtsvorgänger" relation [source],
    .fact "Der bisherige Besitz des Anspruchstellers war gerade dieser Person gegenüber fehlerhaft"
      p.faultyAgainstThisPerson [source], precedingYearGuard f p source]

inductive Remedy where
  | restitution | removal | injunction
  deriving BEq, Repr

def Remedy.source : Remedy → String
  | .restitution => restitutionSource
  | .removal => removalSource
  | .injunction => injunctionSource

def Remedy.exclusionSource : Remedy → String
  | .restitution => restitutionBarSource
  | .removal | .injunction => disturbanceBarSource

def Remedy.label : Remedy → String
  | .restitution => "Wiedereinräumung des Besitzes"
  | .removal => "Beseitigung der Störung"
  | .injunction => "Unterlassung weiterer Störungen"

structure ProtectionFacts where
  incident : Interference
  opponent : Opponent := .perpetrator
  opponentStillPossesses : Evidence := .unknown
  disturbancePersists : Evidence := .unknown
  furtherDisturbancesFeared : Evidence := .unknown
  ownPriorPossession : PriorPossession := {}
  deriving Repr

def remedyBase (f : ProtectionFacts) (remedy : Remedy) : Guard :=
  let circumstances := match remedy with
    | .restitution => Guard.all [f.incident.isKind .deprivation [restitutionSource],
        f.opponent.defect f.incident,
        .fact "Antragsgegner besitzt aktuell die bezeichnete Sache" f.opponentStillPossesses [restitutionSource]]
    | .removal | .injunction =>
      let opponent := match f.opponent with
        | .perpetrator => Guard.top
        | .successor _ => Guard.bottom
      let consequence := match remedy with
        | .removal => Guard.fact "Beseitigungsfähige Störung dauert an" f.disturbancePersists [removalSource]
        | _ => Guard.fact "Weitere Störungen sind konkret zu besorgen" f.furtherDisturbancesFeared [injunctionSource]
      .all [f.incident.isKind .disturbance [remedy.source], opponent, consequence]
  .all [unauthorizedGuard f.incident, circumstances]

def remedyGround (f : ProtectionFacts) (remedy : Remedy) : Guard := .all [remedyBase f remedy,
  .deny (recentDefectGuard f.incident f.ownPriorPossession remedy.exclusionSource)]

def remedyOriginRule (f : ProtectionFacts) (remedy : Remedy) : Branch String :=
  finding s!"possession-remedy-origin-{reprStr remedy}" [remedy.source, remedy.exclusionSource]
    s!"{f.incident.thing.id} gegenüber {f.opponent.person f.incident}"
    s!"Grundvoraussetzungen des Besitzschutzanspruchs auf {remedy.label} sind erfüllt."
    (remedyGround f remedy) f.incident.event.when?

def priorDefectRule (f : ProtectionFacts) (remedy : Remedy) : Branch String :=
  finding s!"possession-prior-defect-{reprStr remedy}" [remedy.exclusionSource] f.incident.thing.id
    s!"Eigene Fehlerhaftigkeit und Erwerb im letzten Jahr schließen den Anspruch auf {remedy.label} aus."
    (.all [remedyBase f remedy, recentDefectGuard f.incident f.ownPriorPossession remedy.exclusionSource])
    f.incident.event.when?

inductive AssertedRight where
  | rightToPossession | rightToDisturb | other | unknown | disputed
  deriving Repr

inductive ObjectionPurpose where
  | independentRight | contestsUnauthorizedAct | other | unknown | disputed
  deriving BEq, Repr

structure ObjectionFacts where
  thing : Thing
  inPossessoryClaim : Evidence := .unknown
  objectionActuallyRaised : Evidence := .unknown
  right : AssertedRight := .unknown
  purpose : ObjectionPurpose := .unknown
  deriving Repr

def objectionScope (f : ObjectionFacts) : Guard :=
  let right := match f.right with
    | .rightToPossession | .rightToDisturb => .yes
    | .other => .no
    | .unknown => .unknown
    | .disputed => .disputed
  .all [f.thing.identified,
    .fact "Einwendung wird in einem solchen Besitzschutzanspruch nach § 861 oder § 862 erhoben"
      f.inPossessoryClaim [objectionSource],
    .fact "Die bezeichnete Einwendung wurde erhoben" f.objectionActuallyRaised [objectionSource],
    .fact "Angeführtes Recht betrifft den Besitz oder die Vornahme der störenden Handlung" right [objectionSource]]

def objectionPurposeGuard (f : ObjectionFacts) (required : ObjectionPurpose) : Guard :=
  .fact "Zweck der Einwendung in diesem Besitzschutzstreit" (match f.purpose with
    | .unknown => .unknown | .disputed => .disputed
    | actual => if actual == required then .yes else .no) [objectionSource]

def independentRightExcludedRule (f : ObjectionFacts) : Branch String :=
  finding "possession-standalone-title-excluded" [objectionSource] f.thing.id
    "Ein materielles Recht zum Besitz oder zur störenden Handlung ist als selbständige Einwendung ausgeschlossen."
    (.all [objectionScope f, objectionPurposeGuard f .independentRight])

def objectionWithinScopeRule (f : ObjectionFacts) : Branch String :=
  finding "possession-title-relevant-to-wrongfulness" [objectionSource] f.thing.id
    "Das angeführte Recht kann zur Begründung der Behauptung fehlender verbotener Eigenmacht geltend gemacht werden."
    (.all [objectionScope f, objectionPurposeGuard f .contestsUnauthorizedAct])

structure JudicialAssertion where
  claim : String
  effectiveAssertion : Observation := .unknown
  broughtByLawsuit : Evidence := .unknown
  deriving Repr

structure FinalJudgment where
  thing : String
  beneficiary : String
  /-- Eintritt der Rechtskraft der besitzstandsbezogenen Feststellung. -/
  occurred : Observation := .unknown
  finalAndBinding : Evidence := .unknown
  establishesRightOnThisThing : Evidence := .unknown
  permitsPossessionMatchingInterference : Evidence := .unknown
  deriving Repr

structure ExtinctionFacts where
  protection : ProtectionFacts
  remedy : Remedy
  claim : String
  annualEnd : EndSetting := .unknown
  lawSuits : List JudicialAssertion := []
  suitsHistoryComplete : Evidence := .unknown
  judgments : List FinalJudgment := []
  judgmentsHistoryComplete : Evidence := .unknown
  deriving Repr

def ExtinctionFacts.claimOrigin (f : ExtinctionFacts) : Guard := .all [
  .check "Untersuchter Besitzschutzanspruch ist eindeutig bezeichnet" !f.claim.isEmpty,
  remedyGround f.protection f.remedy]

def ExtinctionFacts.endDate (f : ExtinctionFacts) : Option Deadlines.Date × Guard :=
  match f.protection.incident.event with
  | .occurred time => endDay time.day 1 f.annualEnd
  | .disputed => (none, .fact "Zeitpunkt der verbotenen Eigenmacht als Jahresfristbeginn" .disputed [lapseSource])
  | _ => (none, .fact "Zeitpunkt der verbotenen Eigenmacht als Jahresfristbeginn" .unknown [lapseSource])

private def omittedEvent (knownComplete : Evidence) (description source : String) : Guard :=
  .all [.deny (.fact "Maßgebliche Ereignisse bis zum Prüfzeitpunkt vollständig erfasst" knownComplete [source]),
    .fact description .unknown [source]]

def timelySuitGuard (f : ExtinctionFacts) (s : JudicialAssertion) : Guard :=
  let incident := f.protection.incident
  let inTime := match s.effectiveAssertion.when? with
    | some time => withinEnd f.endDate time
    | none => .fact "Rechtlich maßgeblicher Zeitpunkt der Klagegeltendmachung" .unknown [lapseSource]
  .all [.check "Klage betrifft den gleichen identifizierten Anspruch" (s.claim == f.claim),
    .fact "Geltendmachung gerade dieses Anspruchs im Wege der Klage" s.broughtByLawsuit [lapseSource],
    s.effectiveAssertion.seen incident.asOf "Rechtlich maßgebliche Klagegeltendmachung" [lapseSource],
    successive incident.event s.effectiveAssertion, inTime]

def ExtinctionFacts.timelySuit (f : ExtinctionFacts) : Guard :=
  .any (omittedEvent f.suitsHistoryComplete "Weiterer qualifizierter fristwahrender Klagevorgang" lapseSource ::
    f.lawSuits.map (timelySuitGuard f))

def extYearGuard (f : ExtinctionFacts) : Guard := .all [
  afterEnd f.endDate f.protection.incident.asOf, .deny f.timelySuit]

def extByYearRule (f : ExtinctionFacts) : Branch String :=
  finding "possession-expired-by-year" [lapseSource] f.claim
    "Der Besitzschutzanspruch erlischt mit Jahresablauf ohne fristwahrende Klage."
    (.all [f.claimOrigin, extYearGuard f])

def timelySuitRule (f : ExtinctionFacts) : Branch String :=
  finding "possession-lawsuit-preserves-year" [lapseSource] f.claim
    "Die fristwahrende Klage schließt das Erlöschen dieses Anspruchs durch Jahresablauf aus."
    (.all [f.claimOrigin, f.timelySuit])

def matchingJudgmentGuard (f : ExtinctionFacts) (j : FinalJudgment) : Guard :=
  let incident := f.protection.incident
  .all [.check "Urteil betrifft dieselbe Sache und spricht dem Täter das Recht zu"
      (j.thing == incident.thing.id && j.beneficiary == incident.actor),
    j.occurred.seen incident.asOf "Eintritt der Rechtskraft der besitzstandsbezogenen Feststellung"
      [titleJudgmentSource],
    successive incident.event j.occurred,
    .fact "Urteil ist rechtskräftig" j.finalAndBinding [titleJudgmentSource],
    .fact "Durch das Urteil ist ein Recht des Täters an der Sache festgestellt"
      j.establishesRightOnThisThing [titleJudgmentSource],
    .fact "Das Recht erlaubt dem Täter, einen seiner Handlungsweise entsprechenden Besitzstand zu verlangen"
      j.permitsPossessionMatchingInterference [titleJudgmentSource]]

def ExtinctionFacts.finalMatchingJudgment (f : ExtinctionFacts) : Guard :=
  .any (omittedEvent f.judgmentsHistoryComplete "Weiteres einschlägiges rechtskräftiges Urteil" titleJudgmentSource ::
    f.judgments.map (matchingJudgmentGuard f))

def extByJudgmentRule (f : ExtinctionFacts) : Branch String :=
  finding "possession-expired-by-judgment" [titleJudgmentSource] f.claim
    "Ein qualifiziertes rechtskräftiges Urteil zum entsprechenden Besitzstand lässt den Anspruch erlöschen."
    (.all [f.claimOrigin, f.finalMatchingJudgment])

def persistingClaimRule (f : ExtinctionFacts) : Branch String :=
  finding "possession-claim-persists" [f.remedy.source, f.remedy.exclusionSource, lapseSource, titleJudgmentSource]
    f.claim s!"Der Anspruch auf {f.remedy.label} besteht in der geprüften Besitzschutzlage fort."
    (.all [f.claimOrigin, .deny (extYearGuard f), .deny f.finalMatchingJudgment])

private theorem guardExclusive (guard : Guard) (positive : Bool) :
    guard.Holds positive → ¬ guard.Holds (!positive) := by
  induction guard generalizing positive with
  | atom premise =>
    cases positive <;> cases evidence : premise.evidence <;> simp [Guard.Holds, evidence]
  | constant value => cases value <;> cases positive <;> simp [Guard.Holds]
  | neg child ih => exact ih (!positive)
  | conj left right ihL ihR =>
    cases positive
    · intro support opposed
      rcases support with evidence | evidence
      · exact ihL false evidence opposed.1
      · exact ihR false evidence opposed.2
    · intro support opposed
      rcases opposed with evidence | evidence
      · exact ihL true support.1 evidence
      · exact ihR true support.2 evidence
  | disj left right ihL ihR =>
    cases positive
    · intro support opposed
      rcases opposed with evidence | evidence
      · exact ihL false support.1 evidence
      · exact ihR false support.2 evidence
    · intro support opposed
      rcases support with evidence | evidence
      · exact ihL true evidence opposed.1
      · exact ihR true evidence opposed.2

private theorem supportRulesOutRefutation (guard : Guard) (support : guard.established = true) :
    guard.established false = false := Bool.eq_false_iff.mpr fun refutation =>
  guardExclusive guard true ((Guard.established_iff guard true).mp support)
    ((Guard.established_iff guard false).mp refutation)

theorem sameServantControlBlocksAcquisition (a : ControlAcquisition) (s : ServantFacts)
    (servant : (sameControlThroughServant a s).established = true) :
    (controlAcquisitionWithServantRule a s).supported = false := by
  simp [controlAcquisitionWithServantRule, Branch.supported, Guard.all, Guard.deny, Guard.established,
    supportRulesOutRefutation _ servant]

theorem temporaryObstacleDoesNotEndPossession (f : ControlEnd)
    (temporarily : f.change = .temporaryImpediment) : (endOfPossessionRule f).supported = false := by
  simp [endOfPossessionRule, finding, Branch.supported, temporarily, Guard.all, Guard.established, Guard.fact]

theorem statutoryPermissionBlocksUnauthorizedAct (f : Interference)
    (permitted : f.lawPermitsAction = .yes) : (unauthorizedRule f).supported = false := by
  simp [unauthorizedRule, finding, Branch.supported, unauthorizedGuard, permitted,
    Guard.all, Guard.deny, Guard.established, Guard.fact]

theorem successorWithoutHeirshipOrPriorKnowledge (f : Interference) (s : SuccessorFacts)
    (noHeir : s.isHeirOfActor = .no) (noKnowledge : s.knewDefectWhenAcquiring = .no) :
    (successorDefectRule f s).supported = false := by
  simp [successorDefectRule, finding, Branch.supported, successorDefectGuard,
    noHeir, noKnowledge, Guard.all, Guard.any, Guard.established, Guard.fact]

theorem noLandRecoveryAfterImmediatePhase (f : PowerFacts)
    (late : f.immediatelyAfterDeprivation = .no) : (powerRule f .landRecovery).supported = false := by
  simp [powerRule, finding, Branch.supported, powerGuard, late, Guard.all, Guard.established, Guard.fact]

theorem recentRelativeDefectBlocksRemedy (f : ProtectionFacts) (remedy : Remedy)
    (defect : (recentDefectGuard f.incident f.ownPriorPossession remedy.exclusionSource).established = true) :
    (remedyOriginRule f remedy).supported = false := by
  simp [remedyOriginRule, finding, Branch.supported, remedyGround, Guard.all, Guard.deny, Guard.established,
    supportRulesOutRefutation _ defect]

theorem legalInvocationBlocksYearExpiry (f : ExtinctionFacts)
    (timely : f.timelySuit.established = true) : (extByYearRule f).supported = false := by
  simp [extByYearRule, finding, Branch.supported, extYearGuard, Guard.all, Guard.deny, Guard.established,
    supportRulesOutRefutation _ timely]

theorem nonFinalJudgmentCannotExtinguish (f : ExtinctionFacts) (j : FinalJudgment)
    (notFinal : j.finalAndBinding = .no) : (matchingJudgmentGuard f j).established = false := by
  simp [matchingJudgmentGuard, notFinal, Guard.all, Guard.established, Guard.fact]

private def instant (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal)
    (second : Fin 86400 := 0) : Moment :=
  ⟨PlainDate.ofYearMonthDayClip year month day, second⟩

private def thing : Thing := ⟨"Bewegliche Sache S", .movable⟩
private def actTime := instant 2025 3 10 28800
private def phaseTime := instant 2025 3 10 29400
private def asOf := instant 2026 3 11 43200

private def actualAcquisition : ControlAcquisition := {
  thing
  acquirer := "Person P"
  asOf
  acquisition := .occurred actTime
  actualControlObtained := .yes
  solelyActingAsPossessionServant := .no }

private def acquiredByAgreement : AgreementAcquisition := {
  thing
  predecessor := "Person B"
  acquirer := "Person P"
  asOf
  agreement := .occurred actTime
  previousPossession := .yes
  agreementOnTransfer := .yes
  acquirerAbleToExerciseControl := .yes
  solelyActingAsPossessionServant := .no }

private def service : ServantFacts := {
  thing
  principal := "Person B"
  servant := "Person P"
  asOf
  phase := .occurred actTime
  relationship := .business
  actualControlForPrincipal := .yes
  mustObeyInstructionsForThing := .yes }

private def relinquished : ControlEnd := {
  thing
  holder := "Person B"
  asOf
  event := .occurred actTime
  heldImmediatelyBefore := .yes
  change := .relinquished }

private def temporary : ControlEnd := { relinquished with change := .temporaryImpediment }

private def inherited : InheritanceFacts := {
  thing
  decedent := "Erblasser B"
  heir := "Erbe E"
  asOf
  succession := .occurred actTime
  possessionAtSuccession := .yes
  establishedHeir := .yes }

private def deprivation : Interference := {
  thing
  holder := "Person B"
  actor := "Person T"
  asOf
  event := .occurred actTime
  kind := .deprivation
  holderPossessedBefore := .yes
  holderConsented := .no
  lawPermitsAction := .no
  actorAcquiredByInterference := .yes }

private def disturbance : Interference := { deprivation with kind := .disturbance, actorAcquiredByInterference := .no }

private def knowingSuccessor : SuccessorFacts := {
  person := "Nachfolger N"
  acquisition := .occurred (instant 2025 3 10 29000)
  acquiredFromActor := .yes
  isHeirOfActor := .no
  knewDefectWhenAcquiring := .yes }

private def heirSuccessor : SuccessorFacts := { knowingSuccessor with
  isHeirOfActor := .yes
  knewDefectWhenAcquiring := .no }

private def innocentSuccessor : SuccessorFacts := { knowingSuccessor with knewDefectWhenAcquiring := .no }

private def defense : PowerFacts := {
  incident := disturbance
  phase := .occurred phaseTime
  stillPossessedAtPhase := .yes
  interferenceOngoingAtPhase := .yes }

private def movableRecovery : PowerFacts := {
  incident := deprivation
  phase := .occurred phaseTime
  freshEncounter := .yes
  freshPursuit := .no }

private def movableLate : PowerFacts := { movableRecovery with freshEncounter := .no }

private def landRecovery : PowerFacts := {
  incident := { deprivation with thing := ⟨"Grundstück X", .land⟩ }
  phase := .occurred phaseTime
  immediatelyAfterDeprivation := .yes }

private def previouslyUnchallenged : PriorPossession := {
  defectRelation := .currentOpponent
  faultyAgainstThisPerson := .no }

private def recentFault : PriorPossession := {
  defectRelation := .opponentPredecessor
  faultyAgainstThisPerson := .yes
  acquired := .occurred (instant 2024 11 1)
  lowerBoundary := some (instant 2024 3 10 28800)
  lowerBoundaryLegallyEstablished := .yes }

private def returnedClaim : ProtectionFacts := {
  incident := deprivation
  opponentStillPossesses := .yes
  ownPriorPossession := previouslyUnchallenged }

private def disturbedClaim : ProtectionFacts := {
  incident := disturbance
  disturbancePersists := .yes
  furtherDisturbancesFeared := .yes
  ownPriorPossession := previouslyUnchallenged }

private def objection : ObjectionFacts := {
  thing
  inPossessoryClaim := .yes
  objectionActuallyRaised := .yes
  right := .rightToPossession
  purpose := .independentRight }

private def expiredClaim : ExtinctionFacts := {
  protection := returnedClaim
  remedy := .restitution
  claim := "Besitzschutzanspruch Z"
  annualEnd := .ordinary .yes
  suitsHistoryComplete := .yes
  judgmentsHistoryComplete := .yes }

private def lastDayClaim : ExtinctionFacts := { expiredClaim with protection := { returnedClaim with
  incident := { deprivation with asOf := instant 2026 3 10 86399 } } }

private def timelyAssertion : JudicialAssertion := ⟨expiredClaim.claim, .occurred (instant 2026 3 10 72000), .yes⟩

private def finalDecision : FinalJudgment := {
  thing := thing.id
  beneficiary := deprivation.actor
  occurred := .occurred (instant 2026 3 8)
  finalAndBinding := .yes
  establishesRightOnThisThing := .yes
  permitsPossessionMatchingInterference := .yes }

private def unresolved (branch : Branch String) : Bool :=
  !branch.guard.established && !branch.guard.established false

theorem acquisitionAndServiceCases :
    (controlAcquisitionRule actualAcquisition).supported = true ∧
    unresolved (controlAcquisitionRule {actualAcquisition with actualControlObtained := .unknown}) = true ∧
    (agreementAcquisitionRule acquiredByAgreement).supported = true ∧
    (agreementAcquisitionRule {acquiredByAgreement with acquirerAbleToExerciseControl := .no}).guard.established false = true ∧
    (servantPossessionRule service).supported = true ∧
    (controlAcquisitionWithServantRule actualAcquisition service).guard.established false = true ∧
    unresolved (servantPossessionRule {service with mustObeyInstructionsForThing := .unknown}) = true := by decide

theorem cessationAndInheritanceCases :
    (endOfPossessionRule relinquished).supported = true ∧
    (endOfPossessionRule {relinquished with change := .otherwiseLost}).supported = true ∧
    (temporaryImpedimentRule temporary).supported = true ∧
    (endOfPossessionRule temporary).guard.established false = true ∧
    (inheritedPossessionRule inherited).supported = true ∧
    unresolved (inheritedPossessionRule {inherited with establishedHeir := .unknown}) = true := by decide

theorem interferenceAndSuccessorCases :
    (unauthorizedRule deprivation).supported = true ∧
    (originalDefectRule deprivation).supported = true ∧
    (unauthorizedRule {deprivation with holderConsented := .yes}).guard.established false = true ∧
    (unauthorizedRule {deprivation with lawPermitsAction := .yes}).guard.established false = true ∧
    unresolved (unauthorizedRule {deprivation with lawPermitsAction := .unknown}) = true ∧
    (successorDefectRule deprivation knowingSuccessor).supported = true ∧
    (successorDefectRule deprivation heirSuccessor).supported = true ∧
    (successorDefectRule deprivation innocentSuccessor).guard.established false = true := by decide

theorem possessionPowerCases :
    (powerRule defense .defensive).supported = true ∧
    (powerRule {defense with interferenceOngoingAtPhase := .no} .defensive).guard.established false = true ∧
    (powerRule movableRecovery .movableRecovery).supported = true ∧
    (powerRule movableLate .movableRecovery).guard.established false = true ∧
    (powerRule landRecovery .landRecovery).supported = true ∧
    unresolved (powerRule {landRecovery with immediatelyAfterDeprivation := .unknown} .landRecovery) = true ∧
    (powerRule {movableRecovery with opponent := .successor knowingSuccessor} .movableRecovery).supported = true ∧
    (powerRule {movableLate with opponent := .successor knowingSuccessor} .movableRecovery).guard.established false = true ∧
    (servantPowerRule defense .defensive service .yes).supported = true ∧
    (servantPowerRule defense .defensive {service with thing := ⟨"Andere Sache", .movable⟩} .yes).guard.established false = true := by decide

theorem possessionProtectionCases :
    (remedyOriginRule returnedClaim .restitution).supported = true ∧
    (remedyOriginRule {returnedClaim with opponent := .successor innocentSuccessor} .restitution).guard.established false = true ∧
    (priorDefectRule {returnedClaim with ownPriorPossession := recentFault} .restitution).supported = true ∧
    (remedyOriginRule {returnedClaim with ownPriorPossession := {recentFault with
      acquired := .occurred (instant 2023 12 1)}} .restitution).supported = true ∧
    unresolved (remedyOriginRule {returnedClaim with ownPriorPossession := {recentFault with
      lowerBoundaryLegallyEstablished := .unknown}} .restitution) = true ∧
    (remedyOriginRule disturbedClaim .removal).supported = true ∧
    (remedyOriginRule disturbedClaim .injunction).supported = true ∧
    (remedyOriginRule {disturbedClaim with disturbancePersists := .no} .removal).guard.established false = true ∧
    (remedyOriginRule {disturbedClaim with disturbancePersists := .no} .injunction).supported = true ∧
    unresolved (remedyOriginRule {disturbedClaim with furtherDisturbancesFeared := .unknown} .injunction) = true ∧
    (priorDefectRule {disturbedClaim with ownPriorPossession := recentFault} .removal).supported = true ∧
    (priorDefectRule {disturbedClaim with ownPriorPossession := recentFault} .injunction).supported = true := by decide

theorem objectionCases :
    (independentRightExcludedRule objection).supported = true ∧
    (objectionWithinScopeRule {objection with purpose := .contestsUnauthorizedAct}).supported = true ∧
    (objectionWithinScopeRule objection).guard.established false = true ∧
    unresolved (objectionWithinScopeRule {objection with purpose := .unknown}) = true := by decide

theorem extinctionCases :
    (extByYearRule expiredClaim).supported = true ∧
    (persistingClaimRule lastDayClaim).supported = true ∧
    (timelySuitRule {expiredClaim with lawSuits := [timelyAssertion]}).supported = true ∧
    (persistingClaimRule {expiredClaim with lawSuits := [timelyAssertion]}).supported = true ∧
    (extByYearRule {expiredClaim with lawSuits := [{timelyAssertion with
      effectiveAssertion := .occurred (instant 2026 3 11)}]}).supported = true ∧
    (extByYearRule {expiredClaim with lawSuits := [{timelyAssertion with broughtByLawsuit := .no}]}).supported = true ∧
    unresolved (extByYearRule {expiredClaim with suitsHistoryComplete := .unknown}) = true ∧
    (extByJudgmentRule {lastDayClaim with judgments := [finalDecision]}).supported = true ∧
    (extByJudgmentRule {expiredClaim with lawSuits := [timelyAssertion], judgments := [finalDecision]}).supported = true ∧
    (extByJudgmentRule {lastDayClaim with judgments := [{finalDecision with
      permitsPossessionMatchingInterference := .no}]}).guard.established false = true ∧
    (extByJudgmentRule {lastDayClaim with judgments := [{finalDecision with
      occurred := .occurred (instant 2025 3 9)}]}).guard.established false = true := by decide

private def demo (id description : String) (findings : List (Branch String))
    (reference : Moment := asOf) : PackageCase :=
  { id, description, findings, asOf := reference.tick? }

private def interferenceDemo (id description : String) (f : Interference) : PackageCase :=
  demo id description [unauthorizedRule f, originalDefectRule f] f.asOf

private def protectiveDemo (id description : String) (f : ProtectionFacts) : PackageCase :=
  demo id description ([Remedy.restitution, .removal, .injunction].flatMap fun kind =>
    [remedyOriginRule f kind, priorDefectRule f kind]) f.incident.asOf

private def extinctionDemo (id description : String) (f : ExtinctionFacts) : PackageCase :=
  demo id description [remedyOriginRule f.protection f.remedy, extByYearRule f, timelySuitRule f,
    extByJudgmentRule f, persistingClaimRule f] f.protection.incident.asOf

def package : Package := {
  id := "possession"
  title := "Besitzerwerb, Besitzlage und Besitzschutz (§§ 854–864 BGB)"
  cases := [
    demo "BS-GEWALT" "P erlangt die tatsächliche Gewalt über die bestimmte Sache in eigener Besitzstellung."
      [controlAcquisitionRule actualAcquisition],
    demo "BS-GEWALT-OFFEN" "Ob P die tatsächliche Gewalt über die bestimmte Sache schon erlangt hat, ist offen."
      [controlAcquisitionRule {actualAcquisition with actualControlObtained := .unknown}],
    demo "BS-EINIGUNG" "B und P sind sich über den Besitzübergang einig. P kann die tatsächliche Gewalt selbständig ausüben."
      [agreementAcquisitionRule acquiredByAgreement],
    demo "BS-EINIGUNG-OHNE-MOEGLICHKEIT" "Die Besitzübertragung ist vereinbart, der Erwerber kann die Gewalt aber nicht ausüben."
      [agreementAcquisitionRule {acquiredByAgreement with acquirerAbleToExerciseControl := .no}],
    demo "BS-BESITZDIENER" "P übt dieselbe tatsächliche Gewalt für B im weisungsabhängigen Erwerbsgeschäft aus. Die gegenteilige Rollenzuordnung trägt keinen Besitzerwerb."
      [servantPossessionRule service, controlAcquisitionWithServantRule actualAcquisition service],
    demo "BS-BESITZDIENER-OFFEN" "Ob P auf die Sache bezogene Weisungen von B befolgen muss, bleibt offen."
      [servantPossessionRule {service with mustObeyInstructionsForThing := .unknown}],
    demo "BS-AUFGABE" "Der bisherige Besitzer hat die tatsächliche Gewalt am bezeichneten Zeitpunkt aufgegeben."
      [endOfPossessionRule relinquished],
    demo "BS-VERLUST" "Der bisherige Besitzer verliert die tatsächliche Gewalt anderweitig."
      [endOfPossessionRule {relinquished with change := .otherwiseLost}],
    demo "BS-VORUEBERGEHEND" "Die Ausübung der tatsächlichen Gewalt ist ihrer Natur nach nur vorübergehend verhindert."
      [endOfPossessionRule temporary, temporaryImpedimentRule temporary],
    demo "BS-ERBE" "B besaß die Sache beim Erbfall. E ist als Erbe festgestellt."
      [inheritedPossessionRule inherited],
    demo "BS-ERBE-OFFEN" "Die frühere Besitzstellung ist belegt. Die Erbenstellung der bezeichneten Person ist offen."
      [inheritedPossessionRule {inherited with establishedHeir := .unknown}],
    interferenceDemo "BS-ENTZIEHUNG" "T hat B gegen dessen Willen den Besitz ohne gesetzliche Gestattung entzogen und erlangt." deprivation,
    interferenceDemo "BS-WILLE" "Die Besitzbeeinträchtigung entsprach dem Willen des bisherigen Besitzers." {deprivation with holderConsented := .yes},
    interferenceDemo "BS-GESETZ-ERLAUBT" "Der Eingriff war gesetzlich gestattet." {deprivation with lawPermitsAction := .yes},
    interferenceDemo "BS-ERLAUBNIS-OFFEN" "Ob gerade dieser Eingriff gesetzlich gestattet war, bleibt offen." {deprivation with lawPermitsAction := .unknown},
    demo "BS-NACHFOLGE-KENNTNIS" "N erwarb den Besitz vom fehlerhaften Besitzer und kannte dessen Fehlerhaftigkeit schon bei Erwerb."
      [successorDefectRule deprivation knowingSuccessor],
    demo "BS-NACHFOLGE-ERBE" "N ist Erbe des fehlerhaften Besitzers. Beim Besitzerwerb kannte er die Fehlerhaftigkeit nicht."
      [successorDefectRule deprivation heirSuccessor],
    demo "BS-NACHFOLGE-SPAETER-KENNTNIS" "N ist kein Erbe des fehlerhaften Besitzers und erfuhr erst nach Erwerb von der Fehlerhaftigkeit."
      [successorDefectRule deprivation innocentSuccessor],
    demo "BS-BESITZWEHR" "Die verbotene Besitzstörung dauert in der geprüften Phase an und der Besitzer hat weiterhin Besitz."
      [powerRule defense .defensive],
    demo "BS-BESITZWEHR-BEENDET" "Die Besitzstörung war bei der bewerteten Phase bereits beendet."
      [powerRule {defense with interferenceOngoingAtPhase := .no} .defensive],
    demo "BS-MOBIL-FRISCH" "Bewegliche Sache, verbotene Besitzentziehung und gesetzliches Merkmal der frischen Tat sind belegt."
      [powerRule movableRecovery .movableRecovery],
    demo "BS-MOBIL-FRISCH-FEHLT" "Eine bewegliche Sache wurde entzogen. Beide gesetzlichen Merkmale der frischen Tat sind ausdrücklich verneint."
      [powerRule movableLate .movableRecovery],
    demo "BS-GRUNDSTUECK-SOFORT" "Bei verbotener Besitzentziehung am Grundstück ist die geprüfte Phase rechtlich als sofort danach festgestellt."
      [powerRule landRecovery .landRecovery],
    demo "BS-GRUNDSTUECK-OFFEN" "Das Grundstück wurde verbotenerweise entzogen. Die rechtliche Zeitqualifikation der Phase bleibt offen."
      [powerRule {landRecovery with immediatelyAfterDeprivation := .unknown} .landRecovery],
    demo "BS-KEHR-NACHFOLGER" "Der unmittelbare Nachfolger muss sich die Fehlerhaftigkeit entgegenhalten lassen. Die selbständigen Voraussetzungen des § 859 Abs. 2 sind für diese Phase zusätzlich festgestellt."
      [powerRule {movableRecovery with opponent := .successor knowingSuccessor} .movableRecovery],
    demo "BS-NACHFOLGER-KEINE-FRISCHE-TAT" "Der unmittelbare Nachfolger muss sich die Fehlerhaftigkeit entgegenhalten lassen. Die Voraussetzungen der frischen Tat fehlen."
      [powerRule {movableLate with opponent := .successor knowingSuccessor} .movableRecovery],
    demo "BS-DIENER-BEFUGNIS" "Für B besteht im geprüften Ausschnitt eine Besitzwehrbefugnis. P ist dessen Besitzdiener für dieselbe Sache und diese Besitzlage."
      [servantPowerRule defense .defensive service .yes],
    demo "BS-DIENER-ANDERE-SACHE" "Die belegte Besitzdienerstellung betrifft eine andere Sache."
      [servantPowerRule defense .defensive {service with thing := ⟨"Andere Sache", .movable⟩} .yes],
    protectiveDemo "BS-WIEDEREINRAEUMUNG" "T hat B durch verbotene Eigenmacht den Besitz entzogen und hat ihn weiterhin fehlerhaft inne." returnedClaim,
    protectiveDemo "BS-WIEDER-GUTGLAEUBIGER" "Anspruchsgegner ist der unmittelbare Nachfolger, der weder Erbe ist noch beim Erwerb den Fehler kannte."
      {returnedClaim with opponent := .successor innocentSuccessor},
    protectiveDemo "BS-861-VORFEHLER" "B hatte den Besitz gegenüber dem Rechtsvorgänger des Gegners fehlerhaft und im letzten Jahr erlangt."
      {returnedClaim with ownPriorPossession := recentFault},
    protectiveDemo "BS-861-VORFEHLER-ALT" "Der eigene Besitz war fehlerhaft, wurde aber vor dem rechtlich festgestellten letzten Jahr erlangt."
      {returnedClaim with ownPriorPossession := {recentFault with acquired := .occurred (instant 2023 12 1)}},
    protectiveDemo "BS-861-VORFEHLER-GRENZE-OFFEN" "Eigene Fehlerhaftigkeit ist belegt. Die maßgebliche Grenze des letzten Jahres ist offen."
      {returnedClaim with ownPriorPossession := {recentFault with lowerBoundaryLegallyEstablished := .unknown}},
    protectiveDemo "BS-STOERUNG" "Die verbotene Besitzstörung dauert an und weitere Störungen sind konkret zu besorgen." disturbedClaim,
    protectiveDemo "BS-STOERUNG-BEENDET" "Die konkrete Störung ist beseitigt. Weitere Störungen sind trotzdem konkret zu besorgen."
      {disturbedClaim with disturbancePersists := .no},
    protectiveDemo "BS-STOERUNG-WIEDERHOLUNG-OFFEN" "Die Störung besteht fort, das Risiko weiterer Störungen ist offen."
      {disturbedClaim with furtherDisturbancesFeared := .unknown},
    protectiveDemo "BS-862-VORFEHLER" "Der eigene Besitz wurde gegenüber dem Rechtsvorgänger des Störers fehlerhaft und im letzten Jahr erlangt."
      {disturbedClaim with ownPriorPossession := recentFault},
    demo "BS-863-TITEL" "T führt ein materielles Besitzrecht als selbständige Einwendung im Besitzschutzstreit an."
      [independentRightExcludedRule objection, objectionWithinScopeRule objection],
    demo "BS-863-EIGENMACHT" "T führt das Recht zur Begründung der Behauptung an, die Störung sei keine verbotene Eigenmacht."
      [objectionWithinScopeRule {objection with purpose := .contestsUnauthorizedAct}],
    demo "BS-863-ZWECK-OFFEN" "Zu welchem Zweck das Recht im Besitzschutzstreit geltend gemacht wird, bleibt offen."
      [objectionWithinScopeRule {objection with purpose := .unknown}],
    extinctionDemo "BS-JAHRESABLAUF" "Jahresgrenze nach der Tat ist verstrichen. Eine fristwahrende Klage ist ausdrücklich ausgeschlossen." expiredClaim,
    extinctionDemo "BS-LETZTER-TAG" "Die Prüfung liegt noch am rechtlich maßgeblichen letzten Tag der Jahresfrist." lastDayClaim,
    extinctionDemo "BS-KLAGE-PUENKTLICH" "Gerade dieser Anspruch wurde am gesetzlichen letzten Tag auf rechtlich maßgebliche Weise im Klageweg geltend gemacht."
      {expiredClaim with lawSuits := [timelyAssertion]},
    extinctionDemo "BS-KLAGE-VERSPAETET" "Die einzige rechtlich maßgebliche Klage erfolgte am Tag nach dem Fristablauf."
      {expiredClaim with lawSuits := [{timelyAssertion with effectiveAssertion := .occurred (instant 2026 3 11)}]},
    extinctionDemo "BS-NUR-MAHNUNG" "Vor Jahresende wurde der Anspruch lediglich außergerichtlich geltend gemacht."
      {expiredClaim with lawSuits := [{timelyAssertion with broughtByLawsuit := .no}]},
    extinctionDemo "BS-KLAGE-OFFEN" "Das Kalenderjahr ist abgelaufen. Ob zuvor eine rechtzeitige Klage erfolgte, bleibt offen."
      {expiredClaim with suitsHistoryComplete := .unknown},
    extinctionDemo "BS-URTEIL-QUALIFIZIERT" "Nach der verbotenen Eigenmacht stellt ein rechtskräftiges Urteil das Recht des Täters auf den entsprechenden Besitzstand fest."
      {lastDayClaim with judgments := [finalDecision]},
    extinctionDemo "BS-URTEIL-ANDERER-BESITZSTAND" "Das rechtskräftig festgestellte Recht trägt nur einen anderen Besitzstand."
      {lastDayClaim with judgments := [{finalDecision with permitsPossessionMatchingInterference := .no}]},
    extinctionDemo "BS-URTEIL-NICHT-RECHTSKRAEFTIG" "Das Urteil ist bekannt, Rechtskraft ist ausdrücklich noch nicht eingetreten."
      {lastDayClaim with judgments := [{finalDecision with occurred := .absent, finalAndBinding := .no}]},
    extinctionDemo "BS-URTEIL-VOR-EINGRIFF" "Die einzige rechtskräftige Feststellung datiert schon vor der verbotenen Eigenmacht."
      {lastDayClaim with judgments := [{finalDecision with occurred := .occurred (instant 2025 3 9)}]},
    extinctionDemo "BS-URTEIL-TROTZ-KLAGE" "Fristwahrende Klage und nach der Tat rechtskräftige Feststellung des passenden Rechts liegen vor."
      {expiredClaim with lawSuits := [timelyAssertion], judgments := [finalDecision]} ] }

end GermanLegalLean.BGB.Possession
