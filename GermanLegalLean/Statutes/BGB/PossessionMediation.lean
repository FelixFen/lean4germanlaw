import GermanLegalLean.Statutes.BGB.PossessionPartsAndPursuit
import GermanLegalLean.Statutes.BGB.ClaimReleaseAndAssignment

namespace GermanLegalLean.BGB.PossessionMediation

open AvoidanceGrounds (Moment Observation)
open Possession (Thing ExtinctionFacts)
open PossessionPartsAndPursuit (PursuitCase sameTime)
open ClaimReleaseAndAssignment (Assignment ClaimRef)

abbrev mediationSource := "bgb.868.1.temporary-holding-relationship-establishes-indirect-possession"
abbrev claimsSource := "bgb.869.1.indirect-possessors-remedies-against-unauthorized-interference"
abbrev previousSource := "bgb.869.2.restoration-to-the-previous-possessor"
abbrev ownReturnSource := "bgb.869.2.restoration-to-the-indirect-possessor-if-necessary"
abbrev pursuitSource := "bgb.869.3.pursuit-by-the-indirect-possessor-if-necessary"
abbrev transferSource := "bgb.870.1.transfer-by-assigning-the-claim-for-return"
abbrev multiSource := "bgb.871.1.additional-level-of-indirect-possession"
abbrev ownSource := "bgb.872.1.holding-the-thing-as-ones-own"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def emit (id subject result : String) (sources : List String) (guard : Guard)
    (time : Option Moment := none) : Branch String :=
  ⟨id,sources.eraseDups,subject,result,guard,if guard.established then time.bind (·.tick?) else none⟩

structure ImmediatePossession where
  thing : Thing
  holder : String
  checkedAt : Moment
  actualControl : Evidence := .unknown
  controlledSolelyAsPossessionServant : Evidence := .unknown
  deriving Repr

def ImmediatePossession.establishedAt (d : ImmediatePossession) (source : String) : Guard := .all [
  d.thing.identified,
  .check "Person mit tatsächlicher Gewalt über die konkrete Sache ist bezeichnet" !d.holder.isEmpty,
  fact source "Tatsächliche Gewalt der genannten Person ist im Bezugszeitpunkt belegt" d.actualControl,
  .deny (fact source "Tatsächliche Gewalt wird ausschließlich als Besitzdiener ausgeübt"
    d.controlledSolelyAsPossessionServant)]

inductive MediationKind where
  | usufruct | pledge | agriculturalOrCommercialLease | rental | custody
  | comparable (legallySimilarToSection868 : Evidence)
  | other | unknown | disputed
  deriving Repr

def MediationKind.accepted : MediationKind → Guard
  | .usufruct | .pledge | .agriculturalOrCommercialLease | .rental | .custody => .top
  | .comparable e => fact mediationSource "Das konkrete Rechtsverhältnis entspricht den in § 868 genannten Besitzmittlungsverhältnissen" e
  | .other => .bottom
  | .unknown => gap mediationSource "Art des Besitzmittlungsverhältnisses ist festgestellt"
  | .disputed => fact mediationSource "Art des Besitzmittlungsverhältnisses ist streitig" .disputed

structure Mediation where
  id : String
  thing : Thing
  holder : String
  forWhom : String
  kind : MediationKind
  began : Observation := .unknown
  ended : Observation := .unknown
  relationEffectiveForThisPairAndThing : Evidence := .unknown
  timeLimitedRightToPossess : Evidence := .unknown
  timeLimitedDutyToPossess : Evidence := .unknown
  heldForTheOtherAndRecognizesTheirPossession : Evidence := .unknown
  deriving Repr

def Mediation.stillInEffect (l : Mediation) (time : Moment) : Guard :=
  match l.ended with
  | .occurred finish =>
    if sameTime finish time then
      gap mediationSource "Maßgebliche Reihenfolge von Beendigung der Besitzmittlung und Bezugsereignis ist bestimmt"
    else .check "Das bereits festgestellte Ende liegt erst nach dem Bezugszeitpunkt" (time.noLaterThan finish)
  | .absent => fact mediationSource "Für den Bezugszeitpunkt ist ein Ende des Besitzmittlungsverhältnisses ausgeschlossen" .yes
  | .unknown => gap mediationSource "Ende oder Fortbestand des Besitzmittlungsverhältnisses im Bezugszeitpunkt geprüft"
  | .disputed => fact mediationSource "Ende oder Fortbestand des Besitzmittlungsverhältnisses im Bezugszeitpunkt streitig" .disputed

def Mediation.atTime (l : Mediation) (thing : Thing) (lower : String) (time : Moment) : Guard := .all [
  .check "Bezeichnete Besitzmittlung führt vom nachgewiesenen Besitzer einer Sache zu einer anderen Person"
    (l.thing.id == thing.id && l.holder == lower && !l.id.isEmpty && !l.forWhom.isEmpty && l.forWhom != lower),
  l.kind.accepted,
  l.began.seen time "Besitzmittlungsverhältnis zwischen diesen beiden Personen trat in Kraft" [mediationSource],
  l.stillInEffect time,
  fact mediationSource "Dieses Rechtsverhältnis besteht gerade zwischen diesen Personen für diese Sache"
    l.relationEffectiveForThisPairAndThing,
  .any [fact mediationSource "Die Person ist dem anderen gegenüber auf Zeit zum Besitz berechtigt" l.timeLimitedRightToPossess,
    fact mediationSource "Die Person ist dem anderen gegenüber auf Zeit zum Besitz verpflichtet" l.timeLimitedDutyToPossess],
  fact mediationSource "Die Person besitzt die Sache im Bezugszeitpunkt aufgrund des Verhältnisses für den anderen"
    l.heldForTheOtherAndRecognizesTheirPossession]

structure PossessionChain where
  direct : ImmediatePossession
  links : List Mediation
  claimant : String
  deriving Repr

def PossessionChain.persons (p : PossessionChain) : List String := p.direct.holder :: p.links.map (·.forWhom)

private def chainLinks (thing : Thing) (time : Moment) (claimant : String) : String → List Mediation → Guard
  | lower,[] => .check "Die letzte belegte Stufe endet beim geprüften mittelbaren Besitzer" (lower == claimant)
  | lower,edge :: rest => .all [edge.atTime thing lower time,chainLinks thing time claimant edge.forWhom rest]

def PossessionChain.qualified (p : PossessionChain) : Guard := .all [
  .check "Die Besitzkette benennt mindestens ein Verhältnis und enthält keine wiederholte Person"
    (!p.links.isEmpty && p.persons.eraseDups.length == p.persons.length),
  p.direct.establishedAt mediationSource,
  chainLinks p.direct.thing p.direct.checkedAt p.claimant p.direct.holder p.links]

def PossessionChain.sources (p : PossessionChain) : List String :=
  if p.links.length > 1 then [mediationSource,multiSource] else [mediationSource]

def PossessionChain.classification (p : PossessionChain) : List (Branch String) := [
  emit "possession-mediation-establishes-indirect-possession" p.claimant
    s!"{p.claimant} ist zu diesem Zeitpunkt mittelbarer Besitzer von {p.direct.thing.id}."
    p.sources p.qualified (some p.direct.checkedAt),
  emit "possession-mediation-additional-level-of-indirect-possession" p.claimant
    s!"{p.claimant} besitzt {p.direct.thing.id} mittelbar über mehrere Besitzmittlungsverhältnisse."
    [mediationSource,multiSource]
    (.all [p.qualified,.check "Ein bereits mittelbarer Besitzer vermittelt einer weiteren Person Besitz"
      (p.links.length ≥ 2)]) (some p.direct.checkedAt)]

structure ResumptionReview where
  thing : String
  previousHolder : String
  indirectHolder : String
  request : String
  checkedAt : Moment
  previousHolderCanResume : Evidence := .unknown
  previousHolderWantsToResume : Evidence := .unknown
  deriving Repr

def ResumptionReview.unavailable (r : ResumptionReview) (p : PossessionChain) (request : String)
    (time : Moment) (source : String) : Guard :=
  if r.thing == p.direct.thing.id && r.previousHolder == p.direct.holder && r.indirectHolder == p.claimant &&
      r.request == request && !request.isEmpty && sameTime r.checkedAt time then
    .any [.deny (fact source "Der bisherige Besitzer kann den Besitz bei dem bezeichneten Verlangen wieder übernehmen"
        r.previousHolderCanResume),
      .deny (fact source "Der bisherige Besitzer will den Besitz bei dem bezeichneten Verlangen wieder übernehmen"
        r.previousHolderWantsToResume)]
  else gap source "Rückkehrbereitschaft ist dem bezeichneten Begehren, der Sache, den Personen und dem Zeitpunkt zugeordnet"

structure IndirectProtection where
  chain : PossessionChain
  claim : ExtinctionFacts
  resumption : Option ResumptionReview := none
  chainProvedImmediatelyBeforeInterference : Evidence := .unknown
  remediesAndExpiryFactsConcernThisIndirectClaim : Evidence := .unknown
  deriving Repr

def IndirectProtection.atInterference (r : IndirectProtection) : Guard :=
  let attack := r.claim.protection.incident
  let direct := r.chain.direct
  let src := claimsSource
  if direct.thing.id == attack.thing.id && direct.holder == attack.holder &&
      attack.event.when?.any (sameTime direct.checkedAt) then .all [r.chain.qualified,
    fact src "Die bezeichnete Besitzkette ist unmittelbar vor genau dieser Beeinträchtigung belegt"
      r.chainProvedImmediatelyBeforeInterference]
  else gap src "Besitzkette ist der von verbotener Eigenmacht betroffenen Sache und dem unmittelbaren Besitzer bei diesem Angriff zugeordnet"

def IndirectProtection.persists (r : IndirectProtection) : Guard :=
  let p := r.claim.protection
  .all [r.atInterference,
    .check "Der mittelbare Besitzer und der konkret in Anspruch genommene Täter oder Nachfolger sind verschiedene Personen"
      (r.chain.claimant != p.opponent.person p.incident),
    fact claimsSource "Die für Einwendungen und Erlöschen verwendeten Befunde betreffen den Anspruch dieses mittelbaren Besitzers"
      r.remediesAndExpiryFactsConcernThisIndirectClaim,
    (Possession.persistingClaimRule r.claim).guard]

def IndirectProtection.rules (r : IndirectProtection) : List (Branch String) :=
  let p := r.chain
  let base := Possession.persistingClaimRule r.claim
  let time := r.claim.protection.incident.asOf
  let sources := claimsSource :: (p.sources ++ base.sources)
  let what := s!"{r.claim.claim} von {p.claimant}"
  let subject := s!"{r.claim.claim} an {p.direct.thing.id}"
  let persists := r.persists
  let restitution := .all [persists,
    .check "Der in diesem Fall bestimmte Anspruch betrifft die Wiedereinräumung nach Besitzentziehung"
      (r.claim.remedy == .restitution)]
  let directUnavailable := match r.resumption with
    | some review => review.unavailable p r.claim.claim time ownReturnSource
    | none => gap ownReturnSource "Fähigkeit oder Wille des bisherigen Besitzers zur Wiederübernahme im konkreten Fall geprüft"
  [emit "possession-mediation-protective-claim-persists" what
    s!"{p.claimant} hat als mittelbarer Besitzer einen fortbestehenden Anspruch auf {r.claim.remedy.label}."
    sources persists (some time),
   emit "possession-mediation-restoration-to-previous-holder" subject
    s!"Der gesetzliche Ausgangspunkt ist die Wiedereinräumung an den bisherigen Besitzer {p.direct.holder}."
    (previousSource :: sources) restitution (some time),
   emit "possession-mediation-restoration-to-indirect-holder" subject
    s!"{p.claimant} kann Wiedereinräumung an sich selbst verlangen, weil {p.direct.holder} nicht wieder übernehmen kann oder will."
    (ownReturnSource :: sources) (.all [restitution,directUnavailable]) (some time)]

structure IndirectPursuit where
  chain : PossessionChain
  pursuit : PursuitCase
  leftImmediateControl : Observation := .unknown
  chainProvedImmediatelyBeforeLossOfControl : Evidence := .unknown
  resumption : Option ResumptionReview := none
  deriving Repr

def IndirectPursuit.permissionOwed (r : IndirectPursuit) : Guard :=
  let p := r.pursuit
  let d := r.chain.direct
  let src := pursuitSource
  let bound := .all [
    .check "Der mittelbare Besitz betrifft die verfolgte Sache und gerade den bisherigen unmittelbaren Besitzer"
      (p.thing.id == d.thing.id && p.formerPossessor == d.holder && r.chain.claimant != p.landHolder),
    r.leftImmediateControl.seen p.examinedAt "Verlust der tatsächlichen Gewalt des bisherigen unmittelbaren Besitzers" [src],
    match r.leftImmediateControl.when?,p.arrival.when? with
    | some leftAt,some arrivedAt => .check "Besitzkette ist dem Verlust zugeordnet, der dem Eintreffen auf dem Grundstück vorausging"
        (sameTime d.checkedAt leftAt && leftAt.noLaterThan arrivedAt)
    | _,_ => gap src "Besitzverlust und Eintreffen auf dem Grundstück sind zeitlich zugeordnet",
    fact src "Die Besitzkette ist unmittelbar vor dem Verlust belegt" r.chainProvedImmediatelyBeforeLossOfControl]
  let unable := match r.resumption with
    | some review => review.unavailable r.chain p.id p.examinedAt src
    | none => gap src "Wiederübernahme durch den bisherigen Besitzer beim konkreten Verlangen geprüft"
  .all [bound,r.chain.qualified,p.permissionOwed,unable]

def IndirectPursuit.permissionRule (r : IndirectPursuit) : Branch String :=
  emit "possession-mediation-indirect-holders-permission-to-search-and-remove" r.chain.claimant
    s!"{r.pursuit.landHolder} hat {r.chain.claimant} das Aufsuchen und Wegschaffen von {r.pursuit.thing.id} zu gestatten."
    (pursuitSource :: PossessionPartsAndPursuit.pursuitSource :: r.chain.sources)
    r.permissionOwed (some r.pursuit.examinedAt)

structure ReturnClaim where
  relation : String
  thing : Thing
  claim : ClaimRef
  holderOfReturnClaim : String
  rightIsToSurrenderThisThingFromThatRelationship : Evidence := .unknown
  deriving Repr

def ReturnClaim.matches (c : ReturnClaim) (edge : Mediation) : Guard := .all [
  .check "Herausgabeanspruch betrifft dieselbe Sache, dasselbe Besitzmittlungsverhältnis und die zugehörigen Parteien"
    (c.thing.id == edge.thing.id && c.relation == edge.id && c.claim.debtor == edge.holder &&
      c.holderOfReturnClaim == edge.forWhom && !c.claim.id.isEmpty && !c.claim.legalOrigin.isEmpty),
  fact transferSource "Der bezeichnete Anspruch richtet sich gerade auf Herausgabe dieser Sache aus dem geprüften Besitzmittlungsverhältnis"
    c.rightIsToSurrenderThisThingFromThatRelationship]

structure ReviewedAssignment where
  instrument : String
  claim : ClaimRef
  thing : String
  assignor : String
  assignee : String
  effectiveAt : Moment
  effectiveAssignmentOfEntireReturnClaim : Evidence := .unknown
  deriving Repr

inductive AssignmentProof where
  | reviewed (adjudicated : ReviewedAssignment)
  | underSections398ff (assignment : Assignment)
  | unknown | disputed
  deriving Repr

def AssignmentProof.valid (proof : AssignmentProof) (claim : ReturnClaim) (assignee : String)
    (time : Moment) : Guard :=
  let src := transferSource
  match proof with
  | .reviewed a =>
    if a.claim == claim.claim && a.thing == claim.thing.id && a.assignor == claim.holderOfReturnClaim &&
        a.assignee == assignee && sameTime a.effectiveAt time then .all [
      .check "Rechtsprüfung benennt die Abtretung des konkreten Herausgabeanspruchs" !a.instrument.isEmpty,
      fact src "Abtretung des gesamten geprüften Herausgabeanspruchs zwischen diesen Personen wurde im bestimmten Zeitpunkt wirksam"
        a.effectiveAssignmentOfEntireReturnClaim]
    else gap src "Rechtlich geprüfte Abtretung ist dem konkreten Anspruch, den Parteien und dem Übergangszeitpunkt zugeordnet"
  | .underSections398ff a =>
    if a.claim.claim == claim.claim && a.agreement.left == claim.holderOfReturnClaim && a.agreement.right == assignee then
      .all [(match a.claim.portion.share with
        | .whole => .top
        | .part _ => gap src "Abtretung trägt rechtlich den Besitzübergang an der gesamten bezeichneten Sache"),
        a.effective,
        (match a.life.transferTick a.agreement,time.tick? with
          | some effectiveAt,some checkedAt => .check "Abtretung wird im geprüften Übergangszeitpunkt wirksam" (effectiveAt == checkedAt)
          | _,_ => gap src "Wirksame Abtretung und Übergang sind zeitlich eindeutig zugeordnet")]
    else gap src "Abtretungsbefund bezieht sich auf genau diesen Herausgabeanspruch und diese Parteien"
  | .unknown => gap src "Wirksamkeit der Abtretung des Herausgabeanspruchs zu diesem Zeitpunkt geprüft"
  | .disputed => fact src "Abtretung des konkreten Herausgabeanspruchs ist streitig" .disputed

structure MediatedTransfer where
  original : PossessionChain
  assignee : String
  returnClaim : ReturnClaim
  checkedAt : Moment
  transfer : Observation := .unknown
  chainProvedImmediatelyBeforeTransfer : Evidence := .unknown
  assignment : AssignmentProof := .unknown
  deriving Repr

def MediatedTransfer.acquires (t : MediatedTransfer) : Guard :=
  let src := transferSource
  .all [t.original.qualified,
    .check "Bezeichneter Erwerber und bisheriger mittelbarer Besitzer sind verschieden"
      (!t.assignee.isEmpty && t.assignee != t.original.claimant),
    (if t.original.persons.contains t.assignee then
      gap src "Bei einem bereits beteiligten Erwerber ist der Besitz nach dem Übergang gesondert bestimmt"
     else .top),
    t.transfer.seen t.checkedAt "Wirksamkeitszeitpunkt der bezeichneten Abtretung wird geprüft" [src],
    fact src "Der Abtretende hat diesen mittelbaren Besitz unmittelbar vor dem Übergang" t.chainProvedImmediatelyBeforeTransfer,
    (match t.original.links.getLast?,t.transfer.when? with
    | some last,some time => .all [
      .check "Übertragung bezieht sich auf die zum Übergang geprüfte Besitzkette" (sameTime time t.original.direct.checkedAt),
      t.returnClaim.matches last,t.assignment.valid t.returnClaim t.assignee time]
    | _,_ => gap src "Herausgabeanspruch des bisherigen mittelbaren Besitzers und Zeitpunkt seiner Abtretung sind geklärt")]

def MediatedTransfer.transferRule (t : MediatedTransfer) : Branch String :=
  emit "possession-mediation-transferred-by-assignment-of-return-claim" t.assignee
    s!"{t.assignee} erwirbt den mittelbaren Besitz an {t.original.direct.thing.id} durch Abtretung des Herausgabeanspruchs."
    (transferSource :: t.original.sources) t.acquires t.transfer.when?

inductive CurrentPossession where
  | immediate (asPossessor : ImmediatePossession)
  | indirect (chain : PossessionChain)
  | none | unknown | disputed
  deriving Repr

structure OwnPossession where
  thing : Thing
  holder : String
  checkedAt : Moment
  holding : CurrentPossession
  holdsAsThoughThingBelongedToThisHolder : Evidence := .unknown
  deriving Repr

def OwnPossession.classifies (e : OwnPossession) : Guard :=
  let bound := fun (d : ImmediatePossession) (holder : String) =>
    if d.thing.id == e.thing.id && holder == e.holder && sameTime d.checkedAt e.checkedAt then .top
    else gap ownSource "Belegter Besitz ist genau dieser Sache und Person im geprüften Zeitpunkt zugeordnet"
  .all [e.thing.identified,
    (match e.holding with
    | .immediate d => .all [bound d d.holder,d.establishedAt ownSource]
    | .indirect p => .all [bound p.direct p.claimant,p.qualified]
    | .none => .bottom
    | .unknown => gap ownSource "Unmittelbarer oder mittelbarer Besitz der konkreten Person ist geprüft"
    | .disputed => fact ownSource "Besitz der konkreten Person ist streitig" .disputed),
    fact ownSource "Die Person besitzt diese Sache als ihr gehörend" e.holdsAsThoughThingBelongedToThisHolder]

def OwnPossession.rule (e : OwnPossession) : Branch String :=
  emit "possession-holding-as-ones-own" e.holder s!"{e.holder} ist Eigenbesitzer von {e.thing.id}."
    (ownSource :: (match e.holding with | .indirect p => p.sources | _ => [])) e.classifies (some e.checkedAt)

namespace Examples

open Std.Time

private def stamp (day : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2028 8 day,0⟩
private def bike : Thing := ⟨"Lastenrad L7",.movable⟩
private def direct : ImmediatePossession := ⟨bike,"Nadja",stamp 9,.yes,.no⟩
private def rental : Mediation :=
  ⟨"Mietverhältnis L7",bike,direct.holder,"Robin",.rental,.occurred (stamp 5),.absent,.yes,.yes,.no,.yes⟩
private def custody : Mediation :=
  ⟨"Verwahrung L7",bike,rental.forWhom,"Lian",.custody,.occurred (stamp 3),.absent,.yes,.no,.yes,.yes⟩
private def single : PossessionChain := ⟨direct,[rental],rental.forWhom⟩
private def layered : PossessionChain := ⟨direct,[rental,custody],custody.forWhom⟩
private def cyclic : PossessionChain :=
  {layered with links := [rental,{custody with forWhom := direct.holder}],claimant := direct.holder}

private def attack : Possession.Interference :=
  ⟨bike,direct.holder,"Unbeteiligte Person",stamp 18,.occurred direct.checkedAt,.deprivation,.yes,.no,.no,.yes⟩
private def protection : Possession.ProtectionFacts := {
  incident := attack
  opponentStillPossesses := .yes
  disturbancePersists := .yes
  furtherDisturbancesFeared := .yes
  ownPriorPossession := {defectRelation := .currentOpponent, faultyAgainstThisPerson := .no} }
private def claim : ExtinctionFacts := ⟨protection,.restitution,"Besitzschutz L7",.ordinary .yes,[],.yes,[],.yes⟩
private def resumption : ResumptionReview := ⟨bike.id,direct.holder,single.claimant,claim.claim,attack.asOf,.yes,.yes⟩
private def unable : ResumptionReview := {resumption with previousHolderCanResume := .no,previousHolderWantsToResume := .unknown}
private def unwilling : ResumptionReview := {resumption with previousHolderWantsToResume := .no}
private def indirect : IndirectProtection := ⟨single,claim,some resumption,.yes,.yes⟩
private def disturbance : ExtinctionFacts :=
  {claim with protection.incident.kind := .disturbance,remedy := .removal}
private def selfAsSuccessor : IndirectProtection :=
  let succession : Possession.SuccessorFacts := ⟨single.claimant,.occurred (stamp 12),.yes,.no,.yes⟩
  {indirect with claim.protection.opponent := .successor succession}

private def parcel : Thing := ⟨"Grundstück am Fluss",.land⟩
private def pursuit : PursuitCase :=
  ⟨"Verfolgung L7",bike,parcel,direct.holder,"Sila",attack.asOf,.occurred (stamp 10),.yes,.yes,.yes,.yes,⟨none,.yes⟩⟩
private def laterTaking : PossessionPartsAndPursuit.InterveningTaking :=
  ⟨pursuit.id,bike.id,"Merle",.occurred (stamp 11),.yes⟩
private def followed : IndirectPursuit :=
  ⟨single,pursuit,.occurred direct.checkedAt,.yes,some {unwilling with request := pursuit.id}⟩

private def returned : ReturnClaim :=
  ⟨rental.id,bike,⟨"Herausgabeanspruch H7","Mietverhältnis L7",direct.holder,single.claimant⟩,single.claimant,.yes⟩
private def reviewedAssignment : ReviewedAssignment :=
  ⟨"Abtretung V7",returned.claim,bike.id,single.claimant,"Olivia",direct.checkedAt,.yes⟩
private def transfer : MediatedTransfer :=
  ⟨single,"Olivia",returned,stamp 18,.occurred direct.checkedAt,.yes,.reviewed reviewedAssignment⟩
private def tierTransfer : MediatedTransfer :=
  let upperClaim : ReturnClaim := ⟨custody.id,bike,
    ⟨"Herausgabeanspruch H8","Verwahrung L7",single.claimant,layered.claimant⟩,layered.claimant,.yes⟩
  let assignment : ReviewedAssignment := {
    reviewedAssignment with
    instrument := "Abtretung V8"
    claim := upperClaim.claim
    assignor := upperClaim.holderOfReturnClaim }
  { transfer with original := layered, returnClaim := upperClaim, assignment := .reviewed assignment }

private def statutoryAssignment : Assignment :=
  let time := direct.checkedAt.tick?.getD 0
  let target : ClaimReleaseAndAssignment.PartRef := ⟨returned.claim,.whole⟩
  let grantor := returned.holderOfReturnClaim
  let grantee := transfer.assignee
  let id := "Verfügung V7"
  { claim := ⟨target,(stamp 18).tick?.getD 0,.yes,.yes⟩
    agreement := ⟨id,grantor,grantee,target,⟨"Abtretungsvertrag",time,.yes⟩,.yes,.yes⟩
    creditor := ⟨target,grantor,time,.yes⟩
    life := .existing ⟨"Entstehung des Herausgabeanspruchs",(stamp 5).tick?.getD 0,.yes⟩ .yes
    dischargeHistory := .none .yes
    content := some ⟨target,grantee,grantor,time,.no⟩
    exclusion := .ruledOut .yes
    attachment := some ⟨target,id,time,.ordinaryProperty,.yes⟩ }

private def own : OwnPossession := ⟨bike,direct.holder,direct.checkedAt,.immediate direct,.yes⟩
private def ownIndirect : OwnPossession := {
  own with holder := layered.claimant, holding := .indirect layered }

private def found (rows : List (Branch String)) (id : String) (polarity : Bool := true) : Bool :=
  rows.any (fun b => b.id == id && b.guard.established polarity)

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem verified_temporary_right_or_duty_suffices_only_in_the_exact_possessory_relationship :
    single.qualified.established &&
    {single with links := [{rental with timeLimitedRightToPossess := .no,timeLimitedDutyToPossess := .yes}]}.qualified.established &&
    {single with links := [{rental with kind := .comparable .yes}]}.qualified.established &&
    {single with links := [{rental with ended := .occurred (stamp 8)}]}.qualified.established false &&
    unresolved {single with links := [{rental with ended := .occurred direct.checkedAt}]}.qualified &&
    {single with links := [{rental with began := .occurred (stamp 10)}]}.qualified.established false &&
    {single with links := [{rental with thing := ⟨"Andere Sache",.movable⟩}]}.qualified.established false := by decide

theorem additional_levels_require_an_immediate_possessor_each_link_and_no_cycles :
    layered.qualified.established &&
    found layered.classification "possession-mediation-additional-level-of-indirect-possession" &&
    {layered with links := [custody]}.qualified.established false &&
    {layered with links := [{rental with heldForTheOtherAndRecognizesTheirPossession := .no},custody]}.qualified.established false &&
    {layered with direct.controlledSolelyAsPossessionServant := .yes}.qualified.established false &&
    unresolved {layered with direct.actualControl := .unknown}.qualified &&
    cyclic.qualified.established false := by decide

theorem the_indirect_possessor_receives_the_statutory_possessory_claims_at_the_exact_attack :
    indirect.persists.established &&
    {indirect with claim := disturbance}.persists.established &&
    {indirect with claim := {disturbance with remedy := .injunction}}.persists.established &&
    {indirect with claim.protection.incident.holderConsented := .yes}.persists.established false &&
    unresolved {indirect with remediesAndExpiryFactsConcernThisIndirectClaim := .unknown}.persists &&
    unresolved {indirect with chain.direct.checkedAt := stamp 10}.persists &&
    {indirect with claim.protection.incident.asOf := ⟨PlainDate.ofYearMonthDayClip 2029 8 10,0⟩}.persists.established false := by decide

theorem an_indirect_possessor_cannot_assert_the_remedy_against_themselves :
    let ownAct := {indirect with claim.protection.incident.actor := single.claimant}
    indirect.persists.established && ownAct.persists.established false && selfAsSuccessor.persists.established false :=
  by decide

theorem the_alternative_return_recipient_requires_proved_inability_or_unwillingness :
    let toPrevious := "possession-mediation-restoration-to-previous-holder"
    let toIndirect := "possession-mediation-restoration-to-indirect-holder"
    found indirect.rules toPrevious && found indirect.rules toIndirect false &&
    found {indirect with resumption := some unable}.rules toIndirect &&
    found {indirect with resumption := some unwilling}.rules toIndirect &&
    found {indirect with claim := disturbance,resumption := some unable}.rules toIndirect false &&
    !found {indirect with resumption := some {unable with request := "anderes Verlangen"}}.rules toIndirect := by decide

theorem pursuit_by_the_indirect_possessor_depends_on_both_statutory_conditions :
    followed.permissionOwed.established &&
    {followed with pursuit.taking := ⟨some laterTaking,.yes⟩}.permissionOwed.established false &&
    {followed with resumption := some {resumption with request := pursuit.id}}.permissionOwed.established false &&
    unresolved {followed with resumption := some unwilling}.permissionOwed &&
    {followed with leftImmediateControl := .occurred (stamp 12)}.permissionOwed.established false := by decide

theorem assignment_must_transfer_the_linked_return_claim_between_the_specific_parties :
    let internalAssignment := {reviewedAssignment with assignee := direct.holder}
    transfer.acquires.established && tierTransfer.acquires.established &&
    {transfer with assignment := .reviewed {reviewedAssignment with effectiveAssignmentOfEntireReturnClaim := .no}}.acquires.established false &&
    {transfer with returnClaim.thing := ⟨"Andere Sache",.movable⟩}.acquires.established false &&
    {tierTransfer with returnClaim.claim.debtor := direct.holder}.acquires.established false &&
    {transfer with original.direct.checkedAt := stamp 10}.acquires.established false &&
    unresolved {transfer with assignee := "Dritte Person"}.acquires &&
    unresolved {transfer with assignee := direct.holder,assignment := .reviewed internalAssignment}.acquires := by decide

theorem an_assignment_under_section_398_can_prove_the_exact_possessory_transfer :
    {transfer with assignment := .underSections398ff statutoryAssignment}.acquires.established &&
    unresolved {transfer with assignee := "Dritte Person",assignment := .underSections398ff statutoryAssignment}.acquires &&
    {transfer with assignment := .underSections398ff {statutoryAssignment with life := .notExisting .yes}}.acquires.established false :=
  by decide

theorem actual_possession_as_ones_own_can_be_immediate_or_indirect :
    own.classifies.established && ownIndirect.classifies.established &&
    {own with holding := .none}.classifies.established false &&
    {own with holdsAsThoughThingBelongedToThisHolder := .no}.classifies.established false &&
    unresolved {own with holding := .indirect layered}.classifies := by decide

private def demo (name description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"PM-" ++ name,description,rows,(stamp 18).tick?,[],[]⟩

def cases : List PackageCase := [
  demo "SINGLE-RENTAL" "Die Mieterin besitzt das Lastenrad für den Vermieter. Ihr zeitweiliges Besitzrecht besteht am Prüftag."
    single.classification,
  demo "ENDED-RELATION" "Das bezeichnete Besitzmittlungsverhältnis ist am Prüftag rechtlich bereits beendet."
    {single with links := [{rental with ended := .occurred (stamp 8)}]}.classification,
  demo "TWO-LEVELS" "Die Mieterin besitzt unmittelbar für den Vermieter. Dieser vermittelt aufgrund seiner Verwahrungspflicht einer weiteren Person Besitz."
    layered.classification,
  demo "CIRCULAR-CHAIN" "Die benannten Glieder führen die Besitzmittlung zur unmittelbar besitzenden Person zurück."
    cyclic.classification,
  demo "RESTORE-TO-PREVIOUS-HOLDER" "Das Rad wurde der unmittelbaren Besitzerin durch verbotene Eigenmacht entzogen. Sie ist zur Wiederübernahme fähig und bereit."
    indirect.rules,
  demo "RESTORE-TO-INDIRECT-HOLDER" "Die bisherige unmittelbare Besitzerin kann nach der Entziehung das Rad nicht wieder übernehmen."
    {indirect with resumption := some unable}.rules,
  demo "INDIRECT-REMOVAL-OF-DISTURBANCE" "Eine fortdauernde Störung betrifft die unmittelbare Besitzerin. Der mittelbare Besitzer verlangt Beseitigung."
    {indirect with claim := disturbance}.rules,
  demo "SAME-PERSON-AS-CLAIMANT-AND-DEFENDANT" "Der mittelbare Besitzer ist der Nachfolger, gegen den der Anspruch auf Wiedereinräumung gerichtet wird."
    selfAsSuccessor.rules,
  demo "INDIRECT-PURSUIT" "Das Rad gelangt aus der unmittelbaren Gewalt auf ein fremdbesessenes Grundstück. Die bisherige unmittelbare Besitzerin will es nicht wieder übernehmen."
    [followed.permissionRule],
  demo "TAKING-PRECLUDES-INDIRECT-PURSUIT" "Eine weitere Person hat inzwischen Besitz am Rad erworben."
    [{followed with pursuit.taking := ⟨some laterTaking,.yes⟩}.permissionRule],
  demo "ASSIGN-RETURN-CLAIM" "Der bisherige mittelbare Besitzer tritt den Herausgabeanspruch gegen die unmittelbare Besitzerin wirksam ab."
    [transfer.transferRule],
  demo "ASSIGN-UNDER-SECTION-398" "Eine nach den §§ 398 bis 400 geprüfte Abtretung überträgt den konkret zugeordneten Herausgabeanspruch."
    [{transfer with assignment := .underSections398ff statutoryAssignment}.transferRule],
  demo "ASSIGN-UPPER-LEVEL" "Der oberste mittelbare Besitzer tritt den Herausgabeanspruch gegen seinen Besitzmittler ab. Dieser ist selbst mittelbarer Besitzer."
    [tierTransfer.transferRule],
  demo "WRONG-RETURN-CLAIM" "Der bezeichnete Anspruch betrifft eine andere Sache als das Rad."
    [{transfer with returnClaim.thing := ⟨"Andere Sache",.movable⟩}.transferRule],
  demo "HOLDING-AS-OWN-WITHOUT-TITLE" "Die unmittelbare Besitzerin behandelt die Sache als ihr gehörend, obwohl sie weder Eigentümerin noch gutgläubig ist."
    [own.rule],
  demo "INDIRECT-HOLDING-AS-OWN" "Der oberste mittelbare Besitzer übt seinen Besitz an der Sache als Eigenbesitz aus."
    [ownIndirect.rule]]

end Examples

def package : Package :=
  ⟨"possession-mediation","Mittelbarer und Eigenbesitz (§§ 868–872 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.PossessionMediation
