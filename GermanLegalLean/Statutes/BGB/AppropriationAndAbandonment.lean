import GermanLegalLean.Statutes.BGB.Objects
import GermanLegalLean.Statutes.BGB.Possession

namespace GermanLegalLean.BGB.AppropriationAndAbandonment

open AvoidanceGrounds (Moment Observation)

def appropriationSource := "bgb.958.1.1.appropriation"
def prohibitionSource := "bgb.958.2.1.statutory-prohibition"
def infringedSource := "bgb.958.2.1.another-appropriation-right"
def abandonmentSource := "bgb.959.1.abandonment-of-title"
def wildFreeSource := "bgb.960.1.1.wild-in-freedom"
def wildEnclosureSource := "bgb.960.1.2.wild-in-enclosure"
def wildEscapeSource := "bgb.960.2.1.escaped-wild-animal"
def tamedSource := "bgb.960.3.1.loss-of-return-habit"
def swarmExitSource := "bgb.961.1.departure-of-swarm"
def landEntrySource := "bgb.962.1.pursuit-on-foreign-land"
def vacantDwellingSource := "bgb.962.2.vacant-foreign-dwelling"
def damageSource := "bgb.962.3.damage-compensation"
def mergerSource := "bgb.963.1.co-ownership-after-union"
def shareSource := "bgb.963.1.shares-by-number-pursued"
def extensionSource := "bgb.964.1.extension-of-resident-rights"
def extinguishmentSource := "bgb.964.2.extinction-of-incoming-rights"

inductive Kind where
  | movableThing | immovableThing | wildAnimal | wildFish | otherFish | tamedAnimal | beeSwarm
  | other | unknown | disputed
  deriving BEq, Repr

structure Subject where
  id : String
  kind : Kind
  deriving Repr

structure Context where
  subject : Subject
  asOf : Moment
  applicable : Evidence := .unknown
  animalCorrespondence : Evidence := .unknown
  deriving Repr

def Context.guard (c : Context) : Guard := .all [
  .check "Der Rechtsgegenstand ist bezeichnet" !c.subject.id.isEmpty,
  .fact "Zeitliche und sachliche Anwendbarkeit der bezeichneten Vorschrift" c.applicable]

private def Context.category (c : Context) (kinds : List Kind) (label : String) (refs : List String) : Guard :=
  .fact label (match c.subject.kind with
  | .unknown => .unknown | .disputed => .disputed
  | known => if kinds.contains known then .yes else .no) refs

private def Context.movableAnalogue (c : Context) (source : String) : Guard := .any [
  c.category [.movableThing] "Gegenstand ist eine bewegliche Sache" [source],
  .all [c.category [.wildAnimal, .wildFish, .otherFish, .tamedAnimal, .beeSwarm]
      "Gegenstand ist ein Tier oder ein bezeichnetes Tierkollektiv" [Objects.animalSource],
    .fact "Die Sachvorschrift ist im konkreten Tierfall entsprechend anwendbar"
      c.animalCorrespondence [Objects.analogousSource]]]

private def branch (c : Context) (id : String) (refs : List String) (effect : α) (guard : Guard)
    (event : Observation := .unknown) : Branch α :=
  ⟨id, refs, c.subject.id, effect, guard, event.when?.bind Moment.tick?⟩

private def ordered (label : String) (earlier later : Observation) (strict : Bool)
    (refs : List String) : Guard :=
  match earlier, later with
  | .occurred first, .occurred second =>
    if strict && first.noLaterThan second && second.noLaterThan first then .fact label .unknown refs
    else .check label (first.noLaterThan second)
  | .disputed, _ | _, .disputed => .fact label .disputed refs
  | .absent, _ | _, .absent => .fact label .no refs
  | _, _ => .fact label .unknown refs

private def completeAssessment (label : String) (evidence : Evidence) (refs : List String) : Guard :=
  let recorded := Guard.fact label evidence refs
  .any [recorded, .all [.deny recorded, .fact "Wegen belegter Unvollständigkeit sind weitere Feststellungen erforderlich"
    .unknown refs]]

inductive TitleEffect where
  | ownerless | nonOwnerless | retained (owner : String) | acquired (owner : String)
  | blockedByStatute | blockedByRight | promptWindowRunning
  deriving BEq, Repr

def TitleEffect.text : TitleEffect → String
  | .ownerless => "Der bezeichnete Gegenstand ist aufgrund dieser Vorschrift herrenlos geworden oder in Freiheit herrenlos."
  | .nonOwnerless => "Das bezeichnete Tier ist in diesem gesetzlichen Aufenthaltsfall nicht herrenlos."
  | .retained owner => s!"{owner} hat sein Eigentum durch diesen Vorgang im geprüften Zeitraum nicht verloren."
  | .acquired owner => s!"{owner} hat durch Inbesitznahme als eigene Sache Eigentum erworben."
  | .blockedByStatute => "Das bezeichnete gesetzliche Aneignungsverbot schließt diesen Eigentumserwerb aus."
  | .blockedByRight => "Die Verletzung des bezeichneten Aneignungsrechts eines anderen schließt diesen Eigentumserwerb aus."
  | .promptWindowRunning => "Der rechtlich bestimmte Grenzzeitpunkt liegt noch in der Zukunft. Die fehlende bisherige Verfolgung begründet hier noch keinen feststehenden Eigentumsverlust."

structure Abandonment where
  possession : Possession.ControlEnd
  ownerBeforeSurrender : Evidence := .unknown
  intentToRenounceAtSurrender : Evidence := .unknown
  dispositionRequirements : Evidence := .unknown
  deriving Repr

def abandonRule (c : Context) (a : Abandonment) : Branch TitleEffect :=
  let possession := { a.possession with asOf := c.asOf }
  branch c "959-abandonment" [abandonmentSource] .ownerless (.all [c.guard, c.movableAnalogue abandonmentSource,
    .check "Betroffene Sache ist dieselbe wie bei der bezeichneten Besitzaufgabe" (c.subject.id == possession.thing.id),
    (Possession.endOfPossessionRule possession).guard,
    .fact "Besitzer gab die tatsächliche Gewalt auf" (match possession.change with
      | .relinquished => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no) [abandonmentSource],
    .fact s!"{possession.holder} war zuvor Eigentümer des Gegenstands" a.ownerBeforeSurrender [abandonmentSource],
    .fact "Bei Aufgabe bestand die Absicht, auf das Eigentum zu verzichten"
      a.intentToRenounceAtSurrender [abandonmentSource],
    .fact "Die weiteren rechtlichen Voraussetzungen der Eigentumsaufgabe sind erfüllt"
      a.dispositionRequirements [abandonmentSource]]) possession.event

inductive Habitat where
  | naturalFreedom | zoo | enclosedPrivateWaters | other | unknown | disputed
  deriving BEq, Repr

structure WildResidence where
  habitat : Habitat
  normalFreedomIndependentOfEscape : Evidence := .unknown
  deriving Repr

private def WildResidence.inHabitat (f : WildResidence) (habitat : Habitat) (label : String) : Guard :=
  .fact label (match f.habitat with
    | .unknown => .unknown | .disputed => .disputed
    | known => if known == habitat then .yes else .no)

def wildResidenceRules (c : Context) (f : WildResidence) : List (Branch TitleEffect) :=
  let wild := c.category [.wildAnimal, .wildFish] "Es handelt sich um ein wildes Tier" [wildFreeSource]
  let fish := c.category [.wildFish, .otherFish] "Es handelt sich um einen Fisch" [wildEnclosureSource]
  [branch c "960-wild-in-freedom" [wildFreeSource] .ownerless (.all [c.guard, wild,
      f.inHabitat .naturalFreedom "Wildes Tier befindet sich in natürlicher Freiheit",
      .fact "Der Freiheitszustand ist kein noch unter § 960 Absatz 2 zu prüfender Entlauffall"
        f.normalFreedomIndependentOfEscape [wildFreeSource]]),
   branch c "960-wild-in-zoo" [wildEnclosureSource] .nonOwnerless (.all [c.guard, wild,
      f.inHabitat .zoo "Wildes Tier befindet sich in einem Tiergarten"]),
   branch c "960-fish-private-water" [wildEnclosureSource] .nonOwnerless (.all [c.guard, fish,
      f.inHabitat .enclosedPrivateWaters "Fisch befindet sich in einem Teich oder anderen geschlossenen Privatgewässer"])]

inductive EscapeKind where
  | capturedWildAnimal | departingBeeSwarm
  deriving Repr

def EscapeKind.source : EscapeKind → String
  | .capturedWildAnimal => wildEscapeSource
  | .departingBeeSwarm => swarmExitSource

structure Pursuit where
  subject : String
  owner : String
  exit : Observation := .unknown
  kindOfExitEstablished : Evidence := .unknown
  ownerBeforeExit : Evidence := .unknown
  start : Observation := .unknown
  startUnverzueglich : Evidence := .unknown
  promptWindowEnded : Observation := .unknown
  stopped : Observation := .unknown
  legallyGaveUpPursuit : Evidence := .unknown
  deriving Repr

private def Pursuit.escape (c : Context) (p : Pursuit) (kind : EscapeKind) : Guard :=
  let refs := [kind.source]
  let animal := match kind with
    | .capturedWildAnimal => c.category [.wildAnimal, .wildFish] "Zuvor gefangenes wildes Tier" refs
    | .departingBeeSwarm => c.category [.beeSwarm] "Tatsächlich ausgezogener Bienenschwarm" refs
  .all [c.guard, animal,
    .check "Verfolgung betrifft dasselbe Tier oder denselben Schwarm; bisheriger Eigentümer ist bezeichnet"
      (c.subject.id == p.subject && !p.owner.isEmpty),
    .fact s!"{p.owner} war vor dem Freiwerden oder Auszug Eigentümer" p.ownerBeforeExit refs,
    .fact "Wiedererlangte Freiheit beziehungsweise Auszug im Sinne der bezeichneten Vorschrift"
      p.kindOfExitEstablished refs,
    p.exit.seen c.asOf "Wiedererlangte Freiheit beziehungsweise Auszug" refs]

private def Pursuit.timely (p : Pursuit) (asOf : Moment) (refs : List String) : Guard := .all [
  p.start.seen asOf s!"{p.owner} begann die Verfolgung des bezeichneten Tiers oder Schwarms" refs,
  ordered "Verfolgung begann nach dem Freiwerden oder Auszug" p.exit p.start true refs,
  .fact "Dieser Verfolgungsbeginn war nach den Fallumständen unverzüglich" p.startUnverzueglich refs]

private def Pursuit.gaveUp (p : Pursuit) (asOf : Moment) (refs : List String) : Guard := .all [
  p.stopped.seen asOf "Beendigung der konkreten Verfolgung" refs,
  ordered "Beendigung folgte auf den Verfolgungsbeginn" p.start p.stopped true refs,
  .fact "Der Eigentümer hat die Verfolgung rechtlich aufgegeben" p.legallyGaveUpPursuit refs]

private def Pursuit.withoutTimelyStart (c : Context) (p : Pursuit) (refs : List String) : Guard := .all [
  p.promptWindowEnded.seen c.asOf "Rechtlich festgestellter Ablauf der Möglichkeit unverzüglicher Verfolgung" refs,
  ordered "Ablauf der Möglichkeit unverzüglicher Verfolgung folgt dem Auszug beziehungsweise Freiwerden"
    p.exit p.promptWindowEnded true refs,
  .deny (p.timely (p.promptWindowEnded.when?.getD c.asOf) refs)]

private def Pursuit.windowRunning (c : Context) (p : Pursuit) (refs : List String) : Guard := .all [
  ordered "Der festgestellte Grenzzeitpunkt liegt nach dem Auszug beziehungsweise Freiwerden"
    p.exit p.promptWindowEnded true refs,
  match p.promptWindowEnded with
  | .occurred ending => .check "Bewertung liegt vor dem rechtlich festgestellten Grenzzeitpunkt"
      (!ending.noLaterThan c.asOf)
  | .disputed => .fact "Zeitgrenze unverzüglicher Verfolgung" .disputed refs
  | .absent | .unknown => .fact "Zeitgrenze unverzüglicher Verfolgung" .unknown refs,
  .deny (p.timely c.asOf refs), .deny (p.gaveUp c.asOf refs)]

def pursuitRetained (c : Context) (p : Pursuit) (kind : EscapeKind) : Guard :=
  let refs := [kind.source]
  .all [p.escape c kind, p.timely c.asOf refs, .deny (p.gaveUp c.asOf refs),
    .deny (p.withoutTimelyStart c refs)]

private def pursuitStatus (c : Context) (p : Pursuit) (kind : EscapeKind) : List (Branch TitleEffect) :=
  let refs := [kind.source]
  let eventId := match kind with | .capturedWildAnimal => "960-escaped" | .departingBeeSwarm => "961-swarmed"
  let timeOfLoss := if (Guard.all [p.timely c.asOf refs, .deny (p.withoutTimelyStart c refs)]).established
    then p.stopped else .unknown
  [branch c (eventId ++ "-no-timely-pursuit") refs .ownerless
      (.all [p.escape c kind, p.withoutTimelyStart c refs]) p.promptWindowEnded,
   branch c (eventId ++ "-pursuit-given-up") refs .ownerless
      (.all [p.escape c kind, p.gaveUp c.asOf refs]) timeOfLoss,
   branch c (eventId ++ "-ownership-retained") refs (.retained p.owner) (pursuitRetained c p kind),
   branch c (eventId ++ "-prompt-window-running") refs .promptWindowRunning
      (.all [p.escape c kind, p.windowRunning c refs])]

def escapedWildRules (c : Context) (p : Pursuit) : List (Branch TitleEffect) :=
  pursuitStatus c p .capturedWildAnimal

def swarmExitRules (c : Context) (p : Pursuit) : List (Branch TitleEffect) :=
  pursuitStatus c p .departingBeeSwarm

structure TamedHabit where
  subject : String
  designatedPlace : String
  loss : Observation := .unknown
  habitualReturnGivenUp : Evidence := .unknown
  deriving Repr

def tamedRule (c : Context) (f : TamedHabit) : Branch TitleEffect :=
  branch c "960-tamed-habit-ended" [tamedSource] .ownerless (.all [c.guard,
    c.category [.tamedAnimal] "Das bezeichnete Tier ist gezähmt" [tamedSource],
    .check "Tier und bestimmter Rückkehrort sind derselben Gewohnheit zugeordnet"
      (f.subject == c.subject.id && !f.designatedPlace.isEmpty),
    f.loss.seen c.asOf "Aufgabe der Rückkehrgewohnheit" [tamedSource],
    .fact "Das Tier hat die Gewohnheit der Rückkehr an diesen Ort tatsächlich abgelegt"
      f.habitualReturnGivenUp [tamedSource]]) f.loss

inductive OwnerlessnessAssessment where
  | establishedAtTaking (assessment : Evidence)
  | byAbandonment (facts : Abandonment)
  | byWildResidence (facts : WildResidence)
  | byWildEscape (facts : Pursuit)
  | byTamedHabit (facts : TamedHabit)
  | bySwarmExit (facts : Pursuit)
  deriving Repr

inductive AppropriationRightAssessment where
  | noOtherRightViolated | unknown | disputed
  | assessed (right holder subject : String) (violated : Evidence)
  deriving Repr

structure Taking where
  possession : Possession.ControlAcquisition
  acceptsAsOwn : Evidence := .unknown
  otherwiseEstablishedPossessionAcquisition : Evidence := .unknown
  ownerlessness : OwnerlessnessAssessment := .establishedAtTaking .unknown
  ownerlessnessContinuedToTaking : Evidence := .unknown
  statutoryProhibition : Evidence := .unknown
  otherRight : AppropriationRightAssessment := .unknown
  otherRightAssessmentComplete : Evidence := .unknown
  deriving Repr

private def Taking.ownerlessAt (c : Context) (f : Taking) : Guard :=
  let before := { c with asOf := f.possession.acquisition.when?.getD c.asOf }
  let linked (alternatives : List (Branch TitleEffect)) := Guard.all [
    .any ((alternatives.filter fun b => b.outcome == .ownerless).map Branch.guard),
    .fact "Seit dem bezeichneten Ereignis war der Gegenstand bis unmittelbar zur Besitzergreifung durchgehend herrenlos"
      f.ownerlessnessContinuedToTaking [appropriationSource]]
  match f.ownerlessness with
  | .establishedAtTaking evidence => .fact "Gegenstand war bei der Besitzergreifung herrenlos" evidence [appropriationSource]
  | .byAbandonment facts => linked [abandonRule before facts]
  | .byWildResidence facts => linked (wildResidenceRules before facts)
  | .byWildEscape facts => linked (escapedWildRules before facts)
  | .byTamedHabit facts => linked [tamedRule before facts]
  | .bySwarmExit facts => linked (swarmExitRules before facts)

private def Taking.infringement (c : Context) (f : Taking) : Guard :=
  let result := match f.otherRight with
    | .noOtherRightViolated => .no
    | .unknown => .unknown
    | .disputed => .disputed
    | .assessed right holder subject violation =>
      if !right.isEmpty && !holder.isEmpty && subject == c.subject.id && holder != f.possession.acquirer
      then violation else .unknown
  let label := match f.otherRight with
    | .assessed right holder subject _ =>
      s!"Aneignungsrecht {right} von {holder} an {subject} wurde bei der Besitzergreifung verletzt"
    | _ => "Ein Aneignungsrecht eines anderen wurde bei genau dieser Besitzergreifung verletzt"
  .fact label result [infringedSource]

def appropriationRules (c : Context) (f : Taking) : List (Branch TitleEffect) :=
  let possession := { f.possession with asOf := c.asOf }
  let base := Guard.all [c.guard, c.movableAnalogue appropriationSource,
    .check "Besitzergreifung betrifft den geprüften Gegenstand" (possession.thing.id == c.subject.id),
    .any [(Possession.controlAcquisitionRule possession).guard,
      .all [.check "Der Besitzerwerber ist bezeichnet" !possession.acquirer.isEmpty,
        possession.acquisition.seen c.asOf "Zeitpunkt eines anderweitig festgestellten Besitzerwerbs" [appropriationSource],
        .fact "Besitzerwerb in genau diesem Vorgang ist auf anderer Grundlage rechtlich festgestellt"
          f.otherwiseEstablishedPossessionAcquisition [appropriationSource]]],
    .fact "Der Erwerber nahm den Gegenstand als ihm gehörend in Besitz" f.acceptsAsOwn [appropriationSource],
    f.ownerlessAt c]
  let ban := Guard.fact "Für diese Aneignung gilt ein gesetzliches Verbot" f.statutoryProhibition [prohibitionSource]
  let infringed := f.infringement c
  let noViolation := Guard.all [.deny infringed, match f.otherRight with
    | .assessed .. => completeAssessment "Die Beurteilung erfasst alle für diese Besitzergreifung relevanten Aneignungsrechte Dritter"
        f.otherRightAssessmentComplete [infringedSource]
    | _ => .top]
  [branch c "958-acquisition" [appropriationSource] (.acquired possession.acquirer)
      (.all [base, .deny ban, noViolation]) possession.acquisition,
   branch c "958-statutorily-barred" [prohibitionSource] .blockedByStatute (.all [base, ban]) possession.acquisition,
   branch c "958-another-right-barred" [infringedSource] .blockedByRight (.all [base, infringed]) possession.acquisition]

structure DwellingEntry where
  dwelling : String
  incomingSwarm : String
  residentSwarm : String := ""
  arrival : Observation := .unknown
  swarmEntered : Evidence := .unknown
  dwellingIsForeign : Evidence := .unknown
  occupiedAtEntry : Evidence := .unknown
  deriving Repr

private def DwellingEntry.base (c : Context) (f : DwellingEntry) (source : String) : Guard := .all [
  c.guard, c.category [.beeSwarm] "Einziehender Gegenstand ist ein Bienenschwarm" [source],
  .check "Bienenwohnung und einziehender Schwarm sind sachlich zugeordnet"
    (!f.dwelling.isEmpty && f.incomingSwarm == c.subject.id),
  f.arrival.seen c.asOf "Einzug des bezeichneten Schwarms in diese Bienenwohnung" [source],
  .fact "Der Schwarm ist in diese Bienenwohnung eingezogen" f.swarmEntered [source],
  .fact "Bienenwohnung ist ihm gegenüber eine fremde Bienenwohnung" f.dwellingIsForeign [source]]

structure PursuitExercise where
  subject : String
  actor : String
  atTime : Observation := .unknown
  actuallyDuringPursuit : Evidence := .unknown
  land : String := ""
  landIsForeign : Evidence := .unknown
  purposeOfVacantDwellingMeasure : Evidence := .unknown
  vacancyLegallyContinues : Evidence := .unknown
  deriving Repr

inductive PursuitMeasure where
  | enterLand | exerciseVacantDwellingRight
  deriving Repr

inductive PursuitEffect where
  | permitted (actor location : String) (measure : PursuitMeasure)
  | compensate (actor injured : String)
  deriving Repr

def PursuitEffect.text : PursuitEffect → String
  | .permitted actor location .enterLand => s!"{actor} darf zum bezeichneten Verfolgungszweck das fremde Grundstück {location} betreten."
  | .permitted actor location .exerciseVacantDwellingRight =>
    s!"{actor} hat das zweckgebundene Zugriffsrecht nach § 962 Satz 2 an der fremden unbesetzten Bienenwohnung {location}."
  | .compensate actor injured => s!"{actor} muss den durch die bezeichnete Verfolgungsmaßnahme entstandenen Schaden von {injured} ersetzen."

private def PursuitExercise.base (c : Context) (p : Pursuit) (f : PursuitExercise) (source : String) : Guard := .all [
  .check "Rechtsinhaber, betroffener Bienenschwarm und Verfolgung sind identisch"
    (f.actor == p.owner && f.subject == c.subject.id),
  f.atTime.seen c.asOf "Maßgebliches Ereignis innerhalb der Verfolgung" [source],
  .fact "Die gekennzeichnete Maßnahme geschieht bei genau dieser Verfolgung" f.actuallyDuringPursuit [source],
  pursuitRetained { c with asOf := f.atTime.when?.getD c.asOf } p .departingBeeSwarm]

def landEntryRule (c : Context) (p : Pursuit) (f : PursuitExercise) : Branch PursuitEffect :=
  ⟨"962-enter-foreign-land", [landEntrySource], f.land, .permitted f.actor f.land .enterLand,
    .all [f.base c p landEntrySource, .check "Konkretes Grundstück ist bezeichnet" !f.land.isEmpty,
      .fact "Grundstück ist gegenüber dem Schwarmverfolger fremd" f.landIsForeign [landEntrySource]],
    f.atTime.when?.bind Moment.tick?⟩

def vacantDwellingRule (c : Context) (p : Pursuit) (a : PursuitExercise) (f : DwellingEntry) : Branch PursuitEffect :=
  ⟨"962-vacant-foreign-dwelling", [vacantDwellingSource], f.dwelling,
    .permitted a.actor f.dwelling .exerciseVacantDwellingRight,
    .all [a.base c p vacantDwellingSource, f.base c vacantDwellingSource,
      ordered "Der Schwarm war bei der Ausübung bereits in diese Wohnung eingezogen" f.arrival a.atTime false
        [vacantDwellingSource],
      .deny (.fact "Die Bienenwohnung war bei Einzug bereits mit anderen Bienen besetzt"
        f.occupiedAtEntry [vacantDwellingSource]),
      .fact "Der maßgebliche Nichtbesatz besteht im Prüfungszeitpunkt der Maßnahme fort"
        a.vacancyLegallyContinues [vacantDwellingSource],
      .fact "Ausübung dient dem gesetzlich bezeichneten Zweck in Bezug auf diesen Schwarm"
        a.purposeOfVacantDwellingMeasure [vacantDwellingSource]],
    a.atTime.when?.bind Moment.tick?⟩

structure Damage where
  measure : PursuitMeasure
  location : String
  injured : String
  happened : Observation := .unknown
  permittedMeasurePerformed : Evidence := .unknown
  causalLoss : Evidence := .unknown
  deriving Repr

def damageRule (c : Context) (p : Pursuit) (a : PursuitExercise) (dwelling : Option DwellingEntry)
    (d : Damage) : Branch PursuitEffect :=
  let measure := match d.measure with
    | .enterLand => some (landEntryRule c p a)
    | .exerciseVacantDwellingRight => dwelling.map (vacantDwellingRule c p a)
  ⟨"962-compensate-damage", [damageSource], d.location, .compensate a.actor d.injured,
    .all [match measure with
      | some permission => .all [permission.guard,
          .check "Schaden steht im bezeichneten Grundstücks- oder Wohnungsbezug" (d.location == permission.subject)]
      | none => .fact "Feststellungen zur bezeichneten Maßnahme und zu der betroffenen Wohnung fehlen" .unknown,
      .check "Die geschädigte Person ist bezeichnet und vom Verfolger verschieden" (!d.injured.isEmpty && d.injured != a.actor),
      d.happened.seen c.asOf "Entstehung des konkret bezeichneten Schadens" [damageSource],
      ordered "Schaden entstand bei oder nach der Ausübung" a.atTime d.happened false [damageSource],
      .fact "Die nach § 962 zugelassene Maßnahme wurde tatsächlich vorgenommen"
        d.permittedMeasurePerformed [damageSource],
      .fact "Ein Schaden ist kausal aus der konkreten Maßnahme entstanden" d.causalLoss [damageSource]],
    d.happened.when?.bind Moment.tick?⟩

structure Union where
  united : String
  members : List Pursuit
  joined : Observation := .unknown
  resultingSwarmTaken : Observation := .unknown
  actualUnion : Evidence := .unknown
  wholeSwarmTaken : Evidence := .unknown
  allMembersRecorded : Evidence := .unknown
  multipleOwnerScope : Evidence := .unknown
  deriving Repr

structure Share where
  numberPursued : Nat
  totalNumberPursued : Nat
  deriving BEq, Repr

inductive UnionEffect where
  | belongsToCommunity (owner : String)
  | countShare (owner : String) (share : Option Share)
  deriving Repr

def UnionEffect.text : UnionEffect → String
  | .belongsToCommunity owner => s!"{owner} erhält als verfolgender Eigentümer eine Eigentumsposition am eingefangenen Gesamtschwarm."
  | .countShare owner (some share) => s!"Die Quote von {owner} beträgt {share.numberPursued}/{share.totalNumberPursued}."
  | .countShare owner none => s!"Die Quote von {owner} bleibt bis zur vollständigen Klärung der Verfolgungen offen."

private def Union.memberContext (c : Context) (f : Union) (p : Pursuit) : Context :=
  { c with subject := ⟨p.subject, .beeSwarm⟩, asOf := f.joined.when?.getD c.asOf }

private def Union.memberPursuit (c : Context) (f : Union) (p : Pursuit) : Guard :=
  pursuitRetained (f.memberContext c p) p .departingBeeSwarm

private def Union.base (c : Context) (f : Union) : Guard :=
  let refs := [mergerSource]
  let pursuing := f.members.filter fun p => (f.memberPursuit c p).established
  .all [c.guard, c.category [.beeSwarm] "Der geprüfte Gegenstand ist der Gesamtschwarm" refs,
    .check "Der Gesamtschwarm ist von den einzeln bezeichneten Schwärmen unterscheidbar"
      (c.subject.id == f.united && !(f.members.any fun p => p.subject == f.united)),
    .check "Jeder Ausgangsschwarm wird einmal gezählt und Ausgangsschwärme haben mehrere Eigentümer"
      ((f.members.map (·.subject)).eraseDups.length == f.members.length &&
        1 < (f.members.map (·.owner)).eraseDups.length),
    f.joined.seen c.asOf "Vereinigung der bezeichneten ausgewanderten Schwärme" refs,
    .fact "Die bezeichneten Ausgangsschwärme vereinigten sich zu diesem Gesamtschwarm" f.actualUnion refs,
    .all (f.members.map fun p => p.escape (f.memberContext c p) .departingBeeSwarm),
    .any [.check "Mindestens zwei verschiedene bisherige Eigentümer haben ihr Eigentum bei Vereinigung durch Verfolgung erhalten"
        (1 < (pursuing.map (·.owner)).eraseDups.length),
      .fact "Die Mehrpersonenvoraussetzung bei Vereinigung ist auf einer anderen Rechtsgrundlage festgestellt"
        f.multipleOwnerScope refs],
    f.resultingSwarmTaken.seen c.asOf "Einfangen des Gesamtschwarms als Rechtsereignis" refs,
    ordered "Der Gesamtschwarm wurde bei oder nach seiner Vereinigung eingefangen" f.joined f.resultingSwarmTaken false refs,
    .fact "Der vereinigte Gesamtschwarm wurde eingefangen" f.wholeSwarmTaken refs]

def unionRules (c : Context) (f : Union) : List (Branch UnionEffect) :=
  let refs := [mergerSource, shareSource]
  let complete := Guard.all [completeAssessment "Alle tatsächlich vereinigten Schwärme sind einzeln belegt" f.allMembersRecorded refs,
    .all (f.members.map fun p =>
      let qualified := f.memberPursuit c p
      .any [qualified, .deny qualified])]
  let counted := f.members.filter fun p => (f.memberPursuit c p).established
  (f.members.map (·.owner)).eraseDups.flatMap fun owner =>
    let eligible := Guard.any ((f.members.filter fun p => p.owner == owner).map (f.memberPursuit c))
    let share := if complete.established && !counted.isEmpty then
        some ⟨(counted.filter fun p => p.owner == owner).length, counted.length⟩ else none
    [branch c "963-member-of-ownership" [mergerSource] (.belongsToCommunity owner)
        (.all [f.base c, eligible]) f.resultingSwarmTaken,
     branch c "963-share-by-pursued-swarms" refs (.countShare owner share)
        (.all [f.base c, eligible, complete]) f.resultingSwarmTaken]

inductive RightKind where
  | ownership | otherRight
  deriving Repr

structure RightInSwarm where
  right : String
  holder : String
  subject : String
  kind : RightKind
  existedAtEntry : Evidence := .unknown
  deriving Repr

inductive DwellingEffect where
  | residentRightExtends (right : RightInSwarm) (entrant : String)
  | incomingRightExtinguished (right : RightInSwarm)
  deriving Repr

private def RightInSwarm.name (r : RightInSwarm) : String :=
  match r.kind with
  | .ownership => s!"Eigentum von {r.holder} an {r.subject}"
  | .otherRight => s!"Recht {r.right} von {r.holder} an {r.subject}"

def DwellingEffect.text : DwellingEffect → String
  | .residentRightExtends right entrant => s!"{right.name} erstreckt sich auf den eingezogenen Schwarm {entrant}."
  | .incomingRightExtinguished right => s!"{right.name} erlischt am eingezogenen Schwarm."

def occupiedDwellingRules (c : Context) (f : DwellingEntry) (rights : List RightInSwarm) :
    List (Branch DwellingEffect) :=
  let base := Guard.all [f.base c extensionSource,
    .fact "Bienenwohnung war bereits im Einzugszeitpunkt mit anderen Bienen besetzt"
      f.occupiedAtEntry [extensionSource]]
  rights.flatMap fun right =>
    let known (source : String) := Guard.fact s!"{right.name} bestand im Einzugszeitpunkt"
      right.existedAtEntry [source]
    let named := Guard.check "Recht, Rechtsinhaber und betroffener Schwarm sind bezeichnet"
      (!right.right.isEmpty && !right.holder.isEmpty && !right.subject.isEmpty)
    [branch c "964-resident-right-extends" [extensionSource] (.residentRightExtends right c.subject.id)
        (.all [base, named, known extensionSource,
          .check "Das Recht betrifft den Altbesatz und einen vom einziehenden Schwarm verschiedenen Gegenstand"
            (right.subject == f.residentSwarm && right.subject != c.subject.id)]) f.arrival,
     branch c "964-incoming-right-extinguished" [extinguishmentSource] (.incomingRightExtinguished right)
        (.all [base, named, known extinguishmentSource,
          .check "Das Recht betrifft genau den eingezogenen Schwarm" (right.subject == c.subject.id)]) f.arrival]

private def has (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && b.supported

private def unresolved (branches : List (Branch α)) (id : String) : Bool :=
  branches.any fun b => b.id == id && !b.supported && !(Guard.deny b.guard).established

private def date : Deadlines.Date := Std.Time.PlainDate.ofYearMonthDayClip 2026 6 1

private def moment (seconds : Fin 86400) : Moment := ⟨date, seconds⟩

private def observed (seconds : Fin 86400) : Observation := .occurred (moment seconds)

private def exampleContext (id : String) (kind : Kind) : Context :=
  ⟨⟨id, kind⟩, moment 150, .yes, .yes⟩

private def bag := exampleContext "Tasche T" .movableThing

private def release : Abandonment :=
  { possession := {
      thing := ⟨bag.subject.id, .movable⟩
      holder := "A"
      asOf := bag.asOf
      event := observed 30
      heldImmediatelyBefore := .yes
      change := .relinquished }
    ownerBeforeSurrender := .yes
    intentToRenounceAtSurrender := .yes
    dispositionRequirements := .yes }

private def lost : Abandonment :=
  { release with
    possession := { release.possession with change := .otherwiseLost }
    intentToRenounceAtSurrender := .no }

private def taker : Taking :=
  { possession := {
      thing := release.possession.thing
      acquirer := "B"
      asOf := bag.asOf
      acquisition := observed 80
      actualControlObtained := .yes
      solelyActingAsPossessionServant := .no }
    acceptsAsOwn := .yes
    otherwiseEstablishedPossessionAcquisition := .no
    ownerlessness := .byAbandonment release
    ownerlessnessContinuedToTaking := .yes
    statutoryProhibition := .no
    otherRight := .noOtherRightViolated }

private def barredTaker : Taking := { taker with statutoryProhibition := .yes }

private def infringedTaker : Taking :=
  { taker with otherRight := .assessed "Vorrangrecht V" "C" bag.subject.id .yes }

private def wild := exampleContext "Wildtier W" .wildAnimal

private def freeWild : WildResidence := ⟨.naturalFreedom, .yes⟩

private def fish := exampleContext "Fisch F" .wildFish

private def prompt (subject owner : String) : Pursuit :=
  { subject, owner, exit := observed 10, kindOfExitEstablished := .yes, ownerBeforeExit := .yes,
    start := observed 20, startUnverzueglich := .yes, promptWindowEnded := observed 40,
    stopped := .absent, legallyGaveUpPursuit := .no }

private def neverPursued (p : Pursuit) : Pursuit := { p with start := .absent, startUnverzueglich := .no }

private def gaveUp (p : Pursuit) : Pursuit := { p with stopped := observed 60, legallyGaveUpPursuit := .yes }

private def gaveUpWithTimingOpen (p : Pursuit) : Pursuit := { gaveUp p with startUnverzueglich := .unknown }

private def pursuitOpen (p : Pursuit) : Pursuit := { p with start := .unknown, startUnverzueglich := .unknown }

private def wildPursuit : Pursuit := prompt wild.subject.id "A"

private def tamed := exampleContext "Gezähmtes Tier T" .tamedAnimal

private def definedHabit : TamedHabit := ⟨tamed.subject.id, "Rückkehrort R", observed 90, .yes⟩

private def bees := exampleContext "Schwarm S" .beeSwarm

private def beePursuit : Pursuit := prompt bees.subject.id "A"

private def swarmTaker : Taking :=
  { taker with
    possession := { taker.possession with thing := ⟨bees.subject.id, .other⟩ }
    ownerlessness := .bySwarmExit (neverPursued beePursuit) }

private def pursuitAct : PursuitExercise :=
  ⟨bees.subject.id, beePursuit.owner, observed 110, .yes, "Grundstück G", .yes, .yes, .yes⟩

private def vacant : DwellingEntry :=
  ⟨"Bienenwohnung W", bees.subject.id, "", observed 90, .yes, .yes, .no⟩

private def occupied : DwellingEntry := { vacant with residentSwarm := "Altbesatz R", occupiedAtEntry := .yes }

private def groundDamage : Damage := ⟨.enterLand, pursuitAct.land, "D", observed 110, .yes, .yes⟩

private def dwellingDamage : Damage := ⟨.exerciseVacantDwellingRight, vacant.dwelling, "D", observed 110, .yes, .yes⟩

private def collective := exampleContext "Gesamtschwarm Z" .beeSwarm

private def firstSwarm : Pursuit := prompt "S1" "A"
private def secondSwarm : Pursuit := prompt "S2" "A"
private def thirdSwarm : Pursuit := prompt "S3" "B"
private def unpursuedSwarm : Pursuit := neverPursued (prompt "S4" "C")

private def merged : Union :=
  { united := collective.subject.id, members := [firstSwarm, secondSwarm, thirdSwarm, unpursuedSwarm],
    joined := observed 80, resultingSwarmTaken := observed 120, actualUnion := .yes,
    wholeSwarmTaken := .yes, allMembersRecorded := .yes, multipleOwnerScope := .yes }

private def residentTitle : RightInSwarm := ⟨"RE", "R", occupied.residentSwarm, .ownership, .yes⟩
private def residentRight : RightInSwarm := ⟨"RD", "D", occupied.residentSwarm, .otherRight, .yes⟩
private def incomingTitle : RightInSwarm := ⟨"SE", "A", bees.subject.id, .ownership, .yes⟩
private def incomingRight : RightInSwarm := ⟨"SK", "K", bees.subject.id, .otherRight, .yes⟩
private def holdings : List RightInSwarm := [residentTitle, residentRight, incomingTitle, incomingRight]

theorem appropriationRequiresSeparatePrerequisites :
    has (appropriationRules bag taker) "958-acquisition" = true ∧
    has (appropriationRules bag { taker with acceptsAsOwn := .no }) "958-acquisition" = false ∧
    has (appropriationRules bag barredTaker) "958-statutorily-barred" = true ∧
    has (appropriationRules bag barredTaker) "958-acquisition" = false ∧
    has (appropriationRules bag infringedTaker) "958-another-right-barred" = true ∧
    has (appropriationRules bag infringedTaker) "958-acquisition" = false ∧
    unresolved (appropriationRules bag { taker with statutoryProhibition := .unknown }) "958-acquisition" = true ∧
    unresolved (appropriationRules bag { taker with otherRight := .assessed "V" "C" "Andere Sache" .yes })
      "958-acquisition" = true ∧
    unresolved (appropriationRules bag { taker with
      otherRight := .assessed "V" "C" bag.subject.id .no
      otherRightAssessmentComplete := .no })
      "958-acquisition" = true := by decide

theorem supportedAbandonmentUsesRenunciation (c : Context) (a : Abandonment)
    (supported : (abandonRule c a).supported = true) : a.intentToRenounceAtSurrender = .yes := by
  have rule := (Branch.supported_iff _).1 supported
  exact rule.2.2.2.2.2.2.1

theorem abandonmentAndTimingChecked :
    (abandonRule bag release).supported = true ∧
    (abandonRule bag lost).supported = false ∧
    (abandonRule bag { release with intentToRenounceAtSurrender := .no }).supported = false ∧
    has (appropriationRules bag { taker with ownerlessness := .byAbandonment lost }) "958-acquisition" = false ∧
    has (appropriationRules bag { taker with
      possession := { taker.possession with acquisition := observed 25 } }) "958-acquisition" = false := by decide

theorem wildHabitatAndTamedHabitChecked :
    has (wildResidenceRules wild freeWild) "960-wild-in-freedom" = true ∧
    has (wildResidenceRules wild { freeWild with habitat := .zoo }) "960-wild-in-zoo" = true ∧
    has (wildResidenceRules wild { freeWild with habitat := .zoo }) "960-wild-in-freedom" = false ∧
    has (wildResidenceRules fish { freeWild with habitat := .enclosedPrivateWaters }) "960-fish-private-water" = true ∧
    has (wildResidenceRules wild { freeWild with habitat := .enclosedPrivateWaters }) "960-fish-private-water" = false ∧
    (tamedRule tamed definedHabit).supported = true ∧
    (tamedRule tamed { definedHabit with habitualReturnGivenUp := .no }).supported = false := by decide

theorem pursuitStopsOwnershipLossOnlyWithinItsTimes :
    has (escapedWildRules wild wildPursuit) "960-escaped-ownership-retained" = true ∧
    has (escapedWildRules wild (neverPursued wildPursuit)) "960-escaped-no-timely-pursuit" = true ∧
    has (escapedWildRules { wild with asOf := moment 30 } (neverPursued wildPursuit))
      "960-escaped-no-timely-pursuit" = false ∧
    has (escapedWildRules wild (gaveUp wildPursuit)) "960-escaped-pursuit-given-up" = true ∧
    has (escapedWildRules wild (gaveUp wildPursuit)) "960-escaped-ownership-retained" = false ∧
    unresolved (escapedWildRules wild (pursuitOpen wildPursuit)) "960-escaped-no-timely-pursuit" = true ∧
    has (swarmExitRules bees beePursuit) "961-swarmed-ownership-retained" = true ∧
    has (swarmExitRules bees (neverPursued beePursuit)) "961-swarmed-no-timely-pursuit" = true ∧
    has (swarmExitRules bees (gaveUp beePursuit)) "961-swarmed-pursuit-given-up" = true ∧
    has (swarmExitRules { bees with asOf := moment 30 } (neverPursued beePursuit))
      "961-swarmed-prompt-window-running" = true := by decide

theorem provedAbandonmentDoesNotRequireInitialTimeliness :
    let findings := swarmExitRules bees (gaveUpWithTimingOpen beePursuit)
    ((findings.find? fun b => b.id == "961-swarmed-pursuit-given-up").map fun b =>
      (b.supported, b.eventAt)) = some (true, none) ∧
    unresolved findings "961-swarmed-no-timely-pursuit" = true ∧
    has findings "961-swarmed-ownership-retained" = false := by decide

theorem swarmAppropriationUsesOwnershipStatus :
    has (appropriationRules bees swarmTaker) "958-acquisition" = true ∧
    has (appropriationRules bees { swarmTaker with ownerlessness := .bySwarmExit beePursuit })
      "958-acquisition" = false := by decide

theorem pursuitPermissionAndDamageChecked :
    (landEntryRule bees beePursuit pursuitAct).supported = true ∧
    (landEntryRule bees (gaveUp beePursuit) pursuitAct).supported = false ∧
    (landEntryRule bees beePursuit { pursuitAct with actor := "Unbeteiligter U" }).supported = false ∧
    (vacantDwellingRule bees beePursuit pursuitAct vacant).supported = true ∧
    (vacantDwellingRule bees beePursuit pursuitAct occupied).supported = false ∧
    (damageRule bees beePursuit pursuitAct none groundDamage).supported = true ∧
    (damageRule bees beePursuit pursuitAct none { groundDamage with causalLoss := .no }).supported = false ∧
    (damageRule bees beePursuit pursuitAct (some vacant) dwellingDamage).supported = true := by decide

private def hasShare (c : Context) (f : Union) (holder : String) (expected : Share) : Bool :=
  (unionRules c f).any fun b => match b.outcome with
    | .countShare owner (some share) => owner == holder && share == expected && b.supported
    | _ => false

private def hasMembership (c : Context) (f : Union) (holder : String) : Bool :=
  (unionRules c f).any fun b => match b.outcome with
    | .belongsToCommunity owner => owner == holder && b.supported
    | _ => false

set_option maxRecDepth 8192 in
theorem mergerCountsPursuedSwarms :
    hasShare collective merged "A" ⟨2, 3⟩ = true ∧
    hasShare collective merged "B" ⟨1, 3⟩ = true ∧
    hasMembership collective merged "C" = false ∧
    hasMembership { collective with asOf := moment 105 } merged "A" = false ∧
    hasMembership collective { merged with members := [firstSwarm, firstSwarm, thirdSwarm] } "A" = false := by decide

set_option maxRecDepth 8192 in
theorem mergerUnknownPursuitDoesNotRenormalize :
    let f := { merged with members := [firstSwarm, secondSwarm, pursuitOpen thirdSwarm] }
    hasMembership collective f "A" = true ∧
    hasShare collective f "A" ⟨2, 2⟩ = false ∧
    unresolved (unionRules collective f) "963-share-by-pursued-swarms" = true ∧
    unresolved (unionRules collective { merged with allMembersRecorded := .no })
      "963-share-by-pursued-swarms" = true := by decide

private def hasDwellingRight (c : Context) (f : DwellingEntry) (rightId : String) (extendsResident : Bool) : Bool :=
  (occupiedDwellingRules c f holdings).any fun b => match b.outcome with
    | .residentRightExtends right _ => extendsResident && right.right == rightId && b.supported
    | .incomingRightExtinguished right => !extendsResident && right.right == rightId && b.supported

theorem dwellingExtensionsAndExtinctionsFollowDifferentSwarms :
    hasDwellingRight bees occupied "RE" true = true ∧
    hasDwellingRight bees occupied "RD" true = true ∧
    hasDwellingRight bees occupied "SE" false = true ∧
    hasDwellingRight bees occupied "SK" false = true ∧
    hasDwellingRight bees occupied "RD" false = false ∧
    hasDwellingRight bees occupied "SK" true = false ∧
    hasDwellingRight bees vacant "SE" false = false ∧
    unresolved (occupiedDwellingRules bees { occupied with occupiedAtEntry := .unknown } holdings)
      "964-resident-right-extends" = true := by decide

private def titleCase (id description : String) (c : Context) (rules : List (Branch TitleEffect)) : PackageCase :=
  { id, description, findings := rules.map (·.map TitleEffect.text), asOf := c.asOf.tick?,
    issues := ["Geprüft ist der konkrete Eigentums- oder Besitzstatus nach den bezeichneten Normen. Weitere Erwerbsgründe und Schutzvorschriften sind gesonderte Rechtsfragen."] }

private def pursuitCase (id description : String) (p : Pursuit) (f : PursuitExercise)
    (entry : DwellingEntry := vacant) (damage : Damage := groundDamage) : PackageCase :=
  { id, description, asOf := bees.asOf.tick?,
    findings := [landEntryRule bees p f, vacantDwellingRule bees p f entry, damageRule bees p f (some entry) damage].map
      (·.map PursuitEffect.text),
    issues := ["Befugnis und Schadensersatz sind gesonderte Rechtsfragen. Ausführungsmethoden und Schadenshöhe sind außerhalb dieser Prüfung."] }

private def unionCase (id description : String) (c : Context) (f : Union) : PackageCase :=
  { id, description, asOf := c.asOf.tick?, findings := (unionRules c f).map (·.map UnionEffect.text) }

private def dwellingCase (id description : String) (d : DwellingEntry) : PackageCase :=
  { id, description, asOf := bees.asOf.tick?, findings := (occupiedDwellingRules bees d holdings).map (·.map DwellingEffect.text) }

def package : Package where
  id := "appropriation-and-abandonment"
  title := "§§ 958–964 BGB: Aneignung, Eigentumsaufgabe und besondere Eigentumsfolgen bei Tieren"
  cases := [
    titleCase "V-958-CHAIN" "A gibt das Eigentum an der Tasche wirksam auf. Später ergreift B Besitz als eigene Sache. Die Voraussetzungen beider Schritte sind ausdrücklich festgestellt." bag
      (abandonRule bag release :: appropriationRules bag taker),
    titleCase "V-958-SWARM" "S wird nach dem Auszug mangels unverzüglicher Verfolgung herrenlos. B erwirbt danach Eigenbesitz. Die entsprechende Anwendung und beide Erlaubnisgrenzen sind ausdrücklich geprüft." bees
      (swarmExitRules bees (neverPursued beePursuit) ++ appropriationRules bees swarmTaker),
    titleCase "V-958-BAN" "Die Tasche ist zuvor herrenlos geworden. Ein einschlägiges gesetzliches Aneignungsverbot ist als synthetische Fallprämisse gesetzt." bag (appropriationRules bag barredTaker),
    titleCase "V-958-THIRD-RIGHT" "Die Tasche ist bei Besitzergreifung herrenlos. B verletzt ein konkret bezeichnetes Aneignungsrecht des C an dieser Tasche." bag (appropriationRules bag infringedTaker),
    titleCase "V-958-OPEN" "Beim festgestellten Eigenbesitzerwerb bleibt die Anwendbarkeit eines gesetzlichen Aneignungsverbots offen." bag (appropriationRules bag { taker with statutoryProhibition := .unknown }),
    titleCase "V-958-WRONG-THIRD-RIGHT" "Der Beleg für das Drittaneignungsrecht betrifft allein eine andere Sache. Eine allgemeinere Feststellung über entgegenstehende Rechte fehlt." bag
      (appropriationRules bag { taker with otherRight := .assessed "V" "C" "Andere Sache" .yes }),
    titleCase "V-958-SINGLE-RIGHT-CLEARED" "Für das konkret benannte Aneignungsrecht von C ist eine Verletzung verneint. Die Beurteilung weiterer möglicherweise relevanter Rechte bleibt offen." bag
      (appropriationRules bag { taker with
        otherRight := .assessed "V" "C" bag.subject.id .no
        otherRightAssessmentComplete := .no }),
    titleCase "V-958-FOREIGN-POSSESSION" "B erlangt tatsächliche Gewalt über die vorher herrenlose Tasche, nimmt sie aber nicht als eigene Sache in Besitz." bag (appropriationRules bag { taker with acceptsAsOwn := .no }),
    titleCase "V-959-LOST" "A verliert die Tasche unfreiwillig. Ein Wille zur Eigentumsaufgabe fehlt ausdrücklich." bag
      (abandonRule bag lost :: appropriationRules bag { taker with ownerlessness := .byAbandonment lost }),
    titleCase "V-959-NO-INTENT" "A gibt die tatsächliche Gewalt über die Tasche auf, will aber das Eigentum nicht aufgeben." bag
      [abandonRule bag { release with intentToRenounceAtSurrender := .no }],
    titleCase "V-960-FREE" "Das Wildtier W lebt in natürlicher Freiheit außerhalb eines Entlauffalls." wild (wildResidenceRules wild freeWild),
    titleCase "V-960-ZOO" "W ist ein wildes Tier, das sich in einem Tiergarten befindet." wild (wildResidenceRules wild { freeWild with habitat := .zoo }),
    titleCase "V-960-FISH" "Ein Fisch befindet sich in einem rechtlich als geschlossen festgestellten Privatgewässer." fish (wildResidenceRules fish { freeWild with habitat := .enclosedPrivateWaters }),
    titleCase "V-960-PURSUED" "Das zuvor gefangene Wildtier W erlangt Freiheit. Der Eigentümer verfolgt es unverzüglich und gibt die Verfolgung bis zur Prüfung nicht auf." wild (escapedWildRules wild wildPursuit),
    titleCase "V-960-NOT-PURSUED" "W entläuft und die rechtlich bestimmte Möglichkeit unverzüglicher Verfolgung ist verstrichen. Der Eigentümer hat keine Verfolgung aufgenommen." wild (escapedWildRules wild (neverPursued wildPursuit)),
    titleCase "V-960-PURSUIT-OPEN" "W erlangt die Freiheit. Zur Verfolgung liegen bis zur Bewertung keine entscheidenden Belege vor." wild (escapedWildRules wild (pursuitOpen wildPursuit)),
    titleCase "V-960-PURSUIT-GIVEN-UP" "Der Eigentümer verfolgt W zunächst unverzüglich. Die spätere Aufgabe dieser Verfolgung ist festgestellt." wild (escapedWildRules wild (gaveUp wildPursuit)),
    titleCase "V-960-HABIT-ENDED" "Das gezähmte Tier hat nach festgestellten Umständen seine Gewohnheit zur Rückkehr an R abgelegt." tamed [tamedRule tamed definedHabit],
    titleCase "V-960-HABIT-STILL" "Ein Ausbleiben des gezähmten Tiers ist beobachtet. Seine Rückkehrgewohnheit besteht fort." tamed [tamedRule tamed { definedHabit with habitualReturnGivenUp := .no }],
    titleCase "V-961-PURSUED" "Der Eigentümer des ausgezogenen Schwarms verfolgt ihn unverzüglich und hat die Verfolgung bis zur Bewertung nicht aufgegeben." bees (swarmExitRules bees beePursuit),
    titleCase "V-961-PROMPT-WINDOW" "Bei Bewertung nach dem Auszug fehlt ein Verfolgungsbeginn. Die rechtlich bestimmte Möglichkeit unverzüglicher Verfolgung dauert noch an." { bees with asOf := moment 30 }
      (swarmExitRules { bees with asOf := moment 30 } (neverPursued beePursuit)),
    titleCase "V-961-NOT-PURSUED" "Der Eigentümer hat bis zum maßgeblichen Zeitpunkt keine Verfolgung des ausgezogenen Schwarms begonnen." bees (swarmExitRules bees (neverPursued beePursuit)),
    titleCase "V-961-PURSUIT-GIVEN-UP" "Der Eigentümer hat die unverzüglich aufgenommene Verfolgung des ausgezogenen Schwarms später aufgegeben." bees (swarmExitRules bees (gaveUp beePursuit)),
    titleCase "V-961-ABANDONMENT-WITH-TIMING-OPEN" "Der Beginn der Verfolgung und die spätere Aufgabe stehen fest. Die rechtliche Unverzüglichkeit des Beginns und damit der genaue Zeitpunkt des Rechtsverlusts bleiben offen." bees
      (swarmExitRules bees (gaveUpWithTimingOpen beePursuit)),
    pursuitCase "V-962-PERMISSIONS" "Der Eigentümer verfolgt S weiterhin. Fremdes Grundstück und der Einzug in die fremde unbesetzte Bienenwohnung sind belegt. Aus der ausgeübten Maßnahme auf dem Grundstück entstand Schaden." beePursuit pursuitAct,
    pursuitCase "V-962-DWELLING-DAMAGE" "Der Eigentümer übt die zweckgebundene Befugnis an der bisher unbesetzten Bienenwohnung aus. Die Ausübung verursacht einen konkret festgestellten Schaden."
      beePursuit pursuitAct vacant dwellingDamage,
    pursuitCase "V-962-OCCUPIED" "Die fremde Bienenwohnung war bereits im Einzugszeitpunkt mit anderen Bienen besetzt. Ein aus der Verfolgung stammender Schaden ist verneint."
      beePursuit pursuitAct occupied { groundDamage with causalLoss := .no },
    pursuitCase "V-962-PURSUIT-ENDED" "Die unverzüglich begonnene Verfolgung wurde bereits vor der geprüften Maßnahme aufgegeben." (gaveUp beePursuit) pursuitAct,
    unionCase "V-963-EXACT" "Zwei verfolgte Schwärme von A und ein verfolgter Schwarm von B vereinigen sich mit einem unverfolgten Schwarm von C. Der vereinigte Schwarm wird eingefangen." collective merged,
    unionCase "V-963-INCOMPLETE" "A hat seine beiden Schwärme verfolgt. B hat möglicherweise den dritten Schwarm verfolgt. Die Mehrpersonenvoraussetzung ist gesondert festgestellt." collective
      { merged with members := [firstSwarm, secondSwarm, pursuitOpen thirdSwarm] },
    unionCase "V-963-NOT-YET-TAKEN" "Die Schwärme haben sich bereits vereinigt. Das Einfangen des Gesamtschwarms liegt nach dem Bewertungszeitpunkt." { collective with asOf := moment 105 } merged,
    dwellingCase "V-964-OCCUPIED" "S zieht in eine fremde mit R besetzte Bienenwohnung ein. Für R und S sind jeweils Eigentum und ein weiteres Recht belegt." occupied,
    dwellingCase "V-964-VACANT" "S zieht in eine bestätigtermaßen unbesetzte Bienenwohnung ein." vacant,
    dwellingCase "V-964-OCCUPANCY-OPEN" "S ist eingezogen. Die Belegung der fremden Bienenwohnung im Einzugszeitpunkt ist offen." { occupied with occupiedAtEntry := .unknown }]

end GermanLegalLean.BGB.AppropriationAndAbandonment
