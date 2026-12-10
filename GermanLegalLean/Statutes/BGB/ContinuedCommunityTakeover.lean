import GermanLegalLean.Statutes.BGB.ContinuedCommunityDistribution

namespace GermanLegalLean.BGB.ContinuedCommunityTakeover

open FamilySupport ContinuedCommunityJudicial ContinuedCommunitySettlement ContinuedCommunityDistribution
open ContinuedCommunitySuccession
open ContinuedCommunityEntry (descendanceEvidence)
open KinshipAndParentage (Event)
open EstatePartition.PartitionMethods (ObjectKind)
open CommunityDivisionMethod (PrivilegedOrigin TakeoverBasis)

abbrev survivorshipSource := "bgb.1502.1.1.surviving-spouse-may-take-whole-pool-or-assets-against-value"
abbrev noInheritanceSource := "bgb.1502.1.2.survivors-takeover-right-not-inheritable"
abbrev noSurvivorSource := "bgb.1502.2.1.no-survivor-takeover-after-1495-decision"
abbrev groupSource := "bgb.1502.2.2.descendants-may-take-deceased-spouses-qualifying-items-against-value"
abbrev jointSource := "bgb.1502.2.3.descendants-exercise-only-jointly"

inductive TakenObject where
  | wholePool (pool : String) (identifiesEntireUndividedMass : Evidence)
  | item (id : String) (kind : ObjectKind) (stillPartOfExactlyThisPoolAtExam : Evidence)
  deriving Repr

def TakenObject.id : TakenObject → String
  | .wholePool pool _ => pool
  | .item name _ _ => name

def TakenObject.belongs (o : TakenObject) (r : Distribution) (source : String) : Guard :=
  match o with
  | .wholePool pool verified => .all [
    .check "Das ganze zu übernehmende Gesamtgut ist dieselbe ungeteilte Abrechnungsmasse" (pool == r.subject && !pool.isEmpty),
    fact source "Der konkret bezeichnete Gegenstand der Übernahme ist die ganze ungeteilte Masse" verified]
  | .item name _ verified => .all [
    .check "Der konkret zu übernehmende Gegenstand ist identifiziert" !name.isEmpty,
    fact source "Dieser Gegenstand gehört bei der konkreten Prüfung zu genau dieser ungeteilten Masse" verified]

structure TakeoverContext where
  distribution : Distribution
  target : TakenObject
  value : MeasuredAmount
  controllingGroundElsewhereWas1495 : Evidence := .unknown
  deriving Repr

def TakeoverContext.scope (r : TakeoverContext) (source : String) : Guard :=
  .all [r.distribution.pending source,r.target.belongs r.distribution source]

def TakeoverContext.judicialGround (r : TakeoverContext) : Guard :=
  match r.distribution.phase.ending with
  | .courtOrder order => order.ends
  | .establishedElsewhere .. =>
    fact noSurvivorSource "Die eigenständig festgestellte rechtliche Beendigung beruht auf einer konkreten gerichtlichen Aufhebung nach § 1495"
      r.controllingGroundElsewhereWas1495
  | _ => .bottom

structure SurvivorSurvivalRecord where
  aliveWhenProposed : Evidence := .unknown
  subsequentDeathByExamination : Event := {}
  deriving Repr

def SurvivorSurvivalRecord.alive (s : SurvivorSurvivalRecord) (context : TakeoverContext) : Guard :=
  let source := survivorshipSource
  let date := context.distribution.point.atTime
  let earlierStart := context.distribution.phase.original.review.death.died.time
  let fits := match earlierStart,s.subsequentDeathByExamination.time with
    | some entry,some died => decide (entry < died && died ≤ date)
    | _,_ => false
  if s.subsequentDeathByExamination.occurred == .disputed then
    fact source "Der spätere Tod des Überlebenden ist streitig" .disputed
  else if fits && s.subsequentDeathByExamination.occurred == .yes then
    if s.aliveWhenProposed == .yes then
      fact source "Lebensstatus und bestätigter Tod des Überlebenden sind im selben maßgeblichen Zeitpunkt widersprüchlich" .disputed
    else .bottom
  else fact source "Der ursprüngliche Überlebende lebt zum konkret geprüften Zeitpunkt der begehrten Übernahme"
    s.aliveWhenProposed

structure SurvivorTakeover where
  context : TakeoverContext
  survivor : SettlementActor
  history : SurvivorSurvivalRecord
  deriving Repr

def SurvivorTakeover.applies (r : SurvivorTakeover) : Guard :=
  let d := r.context.distribution
  .all [r.context.scope survivorshipSource,.deny r.context.judicialGround,r.history.alive r.context,
    match r.survivor with
    | .survivor _ _ => d.participant r.survivor survivorshipSource
    | _ => .bottom]

structure HeirAssertion where
  assertedBy : String
  assertedRight : String
  deceasedSurvivor : String
  successorOfOriginalSurvivorForThisAssertion : Evidence := .unknown
  seeksPassedPersonalRightFromThisSurvivor : Evidence := .unknown
  survivedOriginalSpouseDied : Event := {}
  deriving Repr

def HeirAssertion.noTransfer (a : HeirAssertion) (r : TakeoverContext) : Guard :=
  let d := r.distribution
  let first := d.phase.original.review.death
  .all [r.scope noInheritanceSource,
    .check "Der behauptete Übergang des Übernahmerechts betrifft den ursprünglichen Überlebenden und den bezeichneten Erben"
      (a.deceasedSurvivor == first.survivor && !a.assertedBy.isEmpty && a.assertedBy != first.survivor && !a.assertedRight.isEmpty),
    a.survivedOriginalSpouseDied.byCutoff noInheritanceSource "Der nachfolgende Tod dieses Überlebenden ist belegt" d.point.atTime,
    (match first.died.time,a.survivedOriginalSpouseDied.time with
     | some firstDeath,some secondDeath => .check "Der Tod des Überlebenden folgt auf den ursprünglichen Todesfall" (firstDeath < secondDeath)
     | _,_ => gap noInheritanceSource "Schicksal des ursprünglichen Überlebenden und Eintritt der Fortsetzung sind zeitlich zugeordnet"),
    fact noInheritanceSource "Der Berufene tritt tatsächlich für einen aus diesem Nachlass abgeleiteten Anspruch auf"
      a.successorOfOriginalSurvivorForThisAssertion,
    fact noInheritanceSource "Der Erbe möchte gerade das persönliche gesetzliche Übernahmerecht des Überlebenden erwerben"
      a.seeksPassedPersonalRightFromThisSurvivor]

structure TakeoverExercise where
  document : String
  target : String
  party : String
  exercisedAt : Event
  actuallyAndLegallyExercisedInThisCase : Evidence := .unknown
  followsEndWithinSameTick : Evidence := .unknown
  beforeDivisionWithinSameTick : Evidence := .unknown
  targetWasThenWithinThisMass : Evidence := .unknown
  survivorAliveAndLegallyEligibleWhenExercised : Evidence := .unknown
  survivorActedBeforeTheLaterDeathWithinSameTick : Evidence := .unknown
  replacementStillOwedAtCurrentExamination : Evidence := .unknown
  deriving Repr

def TakeoverExercise.forParty (e : TakeoverExercise) (r : TakeoverContext) (party source : String) : Guard :=
  let d := r.distribution
  if e.target != r.target.id || e.party != party then
    gap source "Die konkrete Ausübung betrifft den bezeichneten Übernahmegegenstand und dieselbe Partei"
  else .all [
    .check "Die konkret ausgeübte Übernahme ist bezeichnet" !e.document.isEmpty,
    e.exercisedAt.byCutoff source "Der bezeichnete Vorgang der Übernahme ist bis zur Prüfung erfolgt" d.point.atTime,
    (match e.exercisedAt.time with
     | some date => d.phase.pendingAt ⟨date,e.followsEndWithinSameTick,e.beforeDivisionWithinSameTick⟩ source
     | none => gap source "Die tatsächliche Ausübung ist dem Zeitraum vor Teilung konkret zugeordnet"),
    fact source "Der konkret übernommene Gegenstand gehörte im Zeitpunkt der Ausübung zur ungeteilten Masse"
      e.targetWasThenWithinThisMass,
    fact source "Die bestimmte Partei hat genau dieses Übernahmerecht wirksam ausgeübt"
      e.actuallyAndLegallyExercisedInThisCase]

def SurvivorTakeover.replacementArose (r : SurvivorTakeover) (e : TakeoverExercise) : Guard :=
  let context := r.context
  let source := survivorshipSource
  let person := context.distribution.phase.original.review.death.survivor
  let actualEligibility := fact source "Der bezeichnete Überlebende lebte und war im Zeitpunkt der tatsächlichen Ausübung gesetzlich berechtigt"
    e.survivorAliveAndLegallyEligibleWhenExercised
  .all [e.forParty context person source,.deny context.judicialGround,
    (match r.survivor with
     | .survivor p _ => .check "Der im damaligen Vorgang bezeichnete Rechtsinhaber war derselbe überlebende Ehegatte" (p == person)
     | _ => .bottom),
    match e.exercisedAt.time,r.history.subsequentDeathByExamination.time,r.history.subsequentDeathByExamination.occurred with
    | some acted,some died,.yes =>
      if acted == died then .all [actualEligibility,
        fact source "Die tatsächliche Ausübung lag innerhalb der gemeinsamen Zeitmarke vor dem späteren Tod"
          e.survivorActedBeforeTheLaterDeathWithinSameTick]
      else if died < acted && e.survivorAliveAndLegallyEligibleWhenExercised == .yes then
        fact source "Der belegte frühere Tod und die behauptete anschließende persönliche Ausübung sind widersprüchlich" .disputed
      else actualEligibility
    | _,_,.disputed => fact source "Die für die persönliche Ausübung relevante Todeszeit ist streitig" .disputed
    | _,_,_ => actualEligibility]

def SurvivorTakeover.rules (r : SurvivorTakeover) (exercise : Option TakeoverExercise) (heir : Option HeirAssertion) : List (Branch String) :=
  let context := r.context
  let subject := context.distribution.subject ++ " / " ++ context.target.id ++ " / " ++ r.survivor.person
  let time := some context.distribution.point.atTime
  let value := context.value.checked survivorshipSource "Der rechtlich relevante Wert des tatsächlich übernommenen Gegenstands ist beziffert"
  let exerciseProof := match exercise with
    | some act => r.replacementArose act
    | none => gap survivorshipSource "Die rechtliche und tatsächliche Ausübung dieser konkreten Übernahme ist geprüft"
  [emit "ueberlebender-kann-gesamtgut-oder-bestimmten-gegenstand-gegen-wertersatz-uebernehmen" subject
    "Der Überlebende kann das ganze bezeichnete Gesamtgut oder den konkret bezeichneten Gegenstand gegen Ersatz seines Werts übernehmen."
    [survivorshipSource] r.applies time,
   emit "kein-uebernahmerecht-des-ueberlebenden-nach-gerichtlicher-aufhebung" subject
    "Wegen der gerichtlichen Aufhebung nach § 1495 ist das besondere Übernahmerecht des Überlebenden in dieser Fortsetzung ausgeschlossen."
    [noSurvivorSource] (.all [context.scope noSurvivorSource,context.judicialGround]) time,
   emit "persoenliches-uebernahmerecht-geht-nicht-auf-den-erben-ueber"
    (subject ++ " / " ++ ((heir.map (·.assertedBy)).getD "Erbe"))
    "Das persönliche gesetzliche Übernahmerecht des Überlebenden geht für diesen geltend gemachten Anspruch nicht auf seinen Erben über."
    [noInheritanceSource]
    (match heir with
     | some input => input.noTransfer context
     | none => gap noInheritanceSource "Der konkret aus einem Erbfall behauptete Erwerb des Rechts ist geprüft") time,
   emit "wertersatzpflicht-entstand-aus-der-ausgeuebten-uebernahme" subject
    "Die persönliche wirksam ausgeübte Übernahme begründet zum belegten historischen Zeitpunkt Wertersatz."
    [survivorshipSource] exerciseProof (exercise.bind (·.exercisedAt.time)),
   emit "ueberlebender-schuldet-wertersatz-nach-ausuebung" subject
    (if value.established then s!"Bei der wirksamen Ausübung entstand Wertersatz in Höhe von {context.value.cents} Cent."
     else "Der Betrag des für die tatsächliche Übernahme entstandenen Wertersatzes hängt vom noch zu bestimmenden Wert ab.")
    [survivorshipSource] (.all [exerciseProof,value]) (exercise.bind (·.exercisedAt.time)),
   emit "wertersatz-der-persoenlichen-uebernahme-besteht-heute-noch" subject
    "Der konkret historisch entstandene Anspruch auf Wertersatz ist heute weiterhin offen."
    [survivorshipSource] (.all [exerciseProof,match exercise with
      | some act => fact survivorshipSource "Erfüllung und mögliche spätere Änderungen des konkret entstandenen Anspruchs sind ausgewertet"
          act.replacementStillOwedAtCurrentExamination
      | none => gap survivorshipSource "Der heutige Bestand des entstandenen Ersatzanspruchs ist geprüft"]) time]

structure EarlierTitle where
  originalAgreement : String
  item : String
  formerSpouse : String
  basis : TakeoverBasis
  acquisitionBeforeDeathWithinSameTick : Evidence := .unknown
  deriving Repr

def EarlierTitle.qualified (t : EarlierTitle) (r : TakeoverContext) : Guard :=
  let early := r.distribution.phase.original.review.death
  let source := t.basis.source
  if t.originalAgreement != early.former.agreement.contract.id || t.formerSpouse != early.whoDied || t.item != r.target.id then
    gap groupSource "Früherer Titel, Gegenstand und zuerst verstorbener Ehegatte sind für dieselbe frühere Gütergemeinschaft zugeordnet"
  else match r.target,t.basis with
  | .item _ kind _,.personalUse isExclusive => .all [
    (match kind with
     | .movable | .property => .top
     | .receivable => .bottom
     | .unknown => gap source "Sachqualität des bezeichneten persönlich genutzten Gegenstands ist geprüft"),
    fact source "Die konkrete Sache war ausschließlich zum persönlichen Gebrauch des zuerst verstorbenen Ehegatten bestimmt" isExclusive]
  | .item ..,.contributed person belongs =>
    .all [.check "Der Verstorbene brachte den konkret benannten Gegenstand in das frühere Gesamtgut ein" (person == early.whoDied),
      fact source "Genau dieser Gegenstand wurde durch diesen Ehegatten in den früheren Güterstand eingebracht" belongs]
  | .item ..,.acquired person _ event belongs => .all [
    .check "Der bezeichnete tatsächlich Erwerbende war der zuerst verstorbene Ehegatte" (person == early.whoDied),
    event.byCutoff source "Der begünstigte Erwerb ist bis zur Bewertung in genau dieser Sache belegt" r.distribution.point.atTime,
    (match early.former.agreement.begins.time,early.died.time,event.time with
     | some entered,some died,some acquired => .all [
       .check "Der begünstigte Erwerb fiel in die durch den Tod beendete frühere eheliche Gütergemeinschaft"
         (entered ≤ acquired && acquired ≤ died),
       (if acquired == died then fact source "Der begünstigte Erwerb lag innerhalb dieser Marke bereits vor dem Tod"
          t.acquisitionBeforeDeathWithinSameTick
        else .top)]
     | _,_,_ => gap source "Der begünstigte Erwerb des Gegenstands ist der Zeit der früheren Gütergemeinschaft zugeordnet"),
    fact source "Der konkret zugeordnete Erwerb beruht auf einer der bezeichneten gesetzlichen begünstigten Erwerbsarten" belongs]
  | .item ..,.unknown => gap groupSource "Ein dem zuerst verstorbenen Ehegatten zustehender gesetzlicher Übernahmegrund ist geprüft"
  | .item ..,.disputed => fact groupSource "Ein dem zuerst Verstorbenen zugeordneter Übernahmegrund ist streitig" .disputed
  | .wholePool ..,_ => .bottom

structure DescendantTakeover where
  context : TakeoverContext
  earlier : EarlierTitle
  parties : InterestRoster
  deriving Repr

def DescendantTakeover.ordinaryMerits (r : DescendantTakeover) : Guard :=
  let d := r.context.distribution
  .all [r.context.judicialGround,r.earlier.qualified r.context,
    (match d.phase.ending.formal.effectsAt.time with
     | some date => r.parties.anyRemaining d.phase.original "" date groupSource
     | none => gap groupSource "Die konkret anteilsberechtigten Abkömmlinge sind dem Endzeitpunkt zugeordnet")]

def DescendantTakeover.applies (r : DescendantTakeover) : Guard :=
  .all [r.context.scope groupSource,r.ordinaryMerits]

structure JointTakeoverAssent where
  party : String
  exercise : String
  target : String
  atTime : Tick
  legallyParticipatedByThatExercise : Evidence := .unknown
  deriving Repr

structure JointTakeoverAct where
  act : TakeoverExercise
  signatures : List JointTakeoverAssent
  deriving Repr

def JointTakeoverAct.assent (a : JointTakeoverAct) (person : String) (date : Tick) : Guard :=
  let candidates := a.signatures.filter (fun s =>
    s.party == person && s.exercise == a.act.document && s.target == a.act.target && s.atTime ≤ date)
  if candidates.isEmpty then gap jointSource "Gemeinsame wirksame Beteiligung dieser konkret anteilsberechtigten Person ist festgestellt"
  else fact jointSource "Die konkret anteilsberechtigte Person wirkte an der genau bezeichneten gemeinschaftlichen Ausübung wirksam mit"
    (descendanceEvidence (candidates.map (·.legallyParticipatedByThatExercise)))

def DescendantTakeover.collectiveExercise (r : DescendantTakeover) (j : JointTakeoverAct) : Guard :=
  let d := r.context.distribution
  let original := d.phase.original
  .all [r.ordinaryMerits,
    j.act.forParty r.context d.subject jointSource,
    fact jointSource "Der vollständige Kreis der für den konkreten Übernahmeakt nötigen Anteilsberechtigten wurde geprüft"
      r.parties.allRemainingLegallyIdentified,
    (match d.phase.ending.formal.effectsAt.time,j.act.exercisedAt.time with
     | some ended,some actual =>
       .all (r.parties.people.map fun person =>
         .all [r.parties.forPerson original "" ended person jointSource,j.assent person actual])
     | _,_ => gap jointSource "Anteilsnachweise und tatsächlich gemeinschaftliche Ausübung sind zeitlich zugeordnet")]

def DescendantTakeover.rules (r : DescendantTakeover) (act : Option JointTakeoverAct) : List (Branch String) :=
  let d := r.context.distribution
  let subject := d.subject ++ " / " ++ r.context.target.id
  let date := some d.point.atTime
  let exerciseProof := match act with
    | some proof => r.collectiveExercise proof
    | none => gap jointSource "Ob alle konkret Anteilsberechtigten das gesetzliche Recht ausübten, ist geprüft"
  let value := r.context.value.checked groupSource "Der rechtlich relevante Wert des konkret gemeinschaftlich übernommenen Gegenstands wurde beziffert"
  [emit "alle-anteilsberechtigten-koennen-beguenstigten-gegenstand-gegen-wert-uebernehmen" subject
    "Die Anteilsberechtigten können nach gerichtlicher Aufhebung den konkret entsprechend begünstigten Gegenstand gegen Ersatz seines Werts übernehmen."
    [groupSource,r.earlier.basis.source] r.applies date,
   emit "uebernahme-durch-anteilsberechtigte-nur-wirksam-gemeinsam" subject
    "Alle für diesen Gegenstand anteilsberechtigten Abkömmlinge haben das nach gerichtlicher Aufhebung allein gemeinschaftlich ausübbare Recht wirksam ausgeübt."
    [jointSource] exerciseProof (act.bind (·.act.exercisedAt.time)),
   emit "wertersatzpflicht-entstand-aus-der-gemeinschaftlichen-ausuebung" subject
    "Die wirksam gemeinschaftlich ausgeübte Übernahme begründet zum belegten historischen Zeitpunkt Wertersatz."
    [groupSource,jointSource] exerciseProof (act.bind (·.act.exercisedAt.time)),
   emit "wertersatz-nach-gemeinsam-ausgeuebter-uebernahme" subject
    (if value.established then s!"Bei der gemeinschaftlichen Ausübung entstand Wertersatz in Höhe von {r.context.value.cents} Cent."
     else "Der Betrag des für die gemeinschaftliche Übernahme entstandenen Wertersatzes hängt vom noch zu bestimmenden Wert ab.")
    [groupSource,jointSource] (.all [exerciseProof,value]) (act.bind (·.act.exercisedAt.time)),
   emit "wertersatz-der-gemeinschaftlichen-uebernahme-besteht-heute-noch" subject
    "Der konkret durch die gemeinschaftliche Ausübung entstandene Anspruch auf Wertersatz ist heute weiterhin offen."
    [groupSource,jointSource] (.all [exerciseProof,match act with
      | some a => fact groupSource "Erfüllung und mögliche spätere Änderungen des konkret entstandenen Anspruchs sind ausgewertet"
          a.act.replacementStillOwedAtCurrentExamination
      | none => gap groupSource "Der heutige Bestand des entstandenen Ersatzanspruchs ist geprüft"]) date]

end GermanLegalLean.BGB.ContinuedCommunityTakeover
