import GermanLegalLean.Statutes.BGB.PostDivorceCare

namespace GermanLegalLean.BGB.PostDivorceReopening

open FamilySupport
open PostDivorceCare (ClaimKey Review ChildCareReview)
open MarriageImpediments (Key)
open KinshipAndParentage (Event)

abbrev revivalSource := "bgb.1586a.1.1.revival-of-care-maintenance-after-ending-the-new-union"
abbrev spousesSource := "bgb.1586a.2.1.later-dissolved-marriage-has-priority"
abbrev partnersSource := "bgb.1586a.2.2.corresponding-priority-for-registered-partnerships"

inductive UnionKind where
  | marriage | registeredPartnership
  deriving BEq, Repr

inductive EndingGround where
  | judicial (decision : String)
  | death (deceased : String)
  | otherLegallyOperative (act : String)
  | unknown
  deriving Repr

structure UnionRecord where
  kind : UnionKind
  parties : Key
  formation : Event
  ending : Event
  unionWasLegallyFormed : Evidence := .unknown
  legalEffectOfEndingThisUnion : Evidence := .unknown
  formedBeforeEndingWithinSameTick : Evidence := .unknown
  ground : EndingGround := .unknown
  deriving Repr

def UnionRecord.identifiedGround (u : UnionRecord) : Guard :=
  match u.ground with
  | .judicial decision | .otherLegallyOperative decision =>
    if decision.isEmpty then gap revivalSource "Der bezeichnete Auflösungsakt ist identifiziert" else .top
  | .death deceased =>
    if u.parties.contains deceased then .top
    else gap revivalSource "Das Todesereignis betrifft eine Person der bezeichneten Verbindung"
  | .unknown => .top

def UnionRecord.validlyEndedBy (u : UnionRecord) (t : Tick) : Guard := .all [
  .check "Die rechtliche Beziehung bezeichnet zwei unterschiedliche Personen und eine konkrete Ehe oder Lebenspartnerschaft"
    (!u.parties.marriage.isEmpty && !u.parties.first.isEmpty && !u.parties.second.isEmpty &&
      u.parties.first != u.parties.second),
  u.formation.byCutoff revivalSource "Diese bestimmte Ehe oder zulässige Lebenspartnerschaft wurde tatsächlich eingegangen" t,
  u.ending.byCutoff revivalSource "Die konkret bezeichnete Ehe oder Lebenspartnerschaft wurde tatsächlich aufgelöst" t,
  fact revivalSource "Für genau diese beiden Personen bestand die rechtlich wirksame Ehe oder zulässige Lebenspartnerschaft"
    u.unionWasLegallyFormed,
  fact revivalSource "Das konkrete Auflösungsereignis hat diese Verbindung rechtlich beendet" u.legalEffectOfEndingThisUnion,
  u.identifiedGround,
  match u.formation.time,u.ending.time with
  | some begins,some ends =>
    if begins == ends then fact revivalSource "Diese Verbindung wurde innerhalb der gemeinsamen Marke vor ihrer Auflösung begründet"
      u.formedBeforeEndingWithinSameTick
    else if begins < ends then .top
    else fact revivalSource "Die angegebene rechtliche Auflösung dieser Verbindung liegt vor ihrer Begründung" .disputed
  | _,_ => gap revivalSource "Begründung und Auflösung derselben Verbindung sind zeitlich zugeordnet"]

structure Context where
  claim : ClaimKey
  previous : UnionRecord
  newUnion : UnionRecord
  assessedAt : Tick
  currentBGBAndCorrespondingPartnershipRulesApply : Evidence := .unknown
  newUnionAfterPreviousEndingWithinSameTick : Evidence := .unknown
  assessmentIsAfterNewEndingWithinSameTick : Evidence := .unknown
  deriving Repr

def Context.scope (c : Context) : Guard := .all [
  .check "Frühere Verbindung, Unterhaltsteil und beide Beteiligte sind einander zugeordnet"
    (c.claim.marriage == c.previous.parties && !c.claim.proceeding.isEmpty && !c.claim.portion.isEmpty &&
      c.previous.parties.contains c.claim.creditor && c.previous.parties.contains c.claim.debtor &&
      c.claim.creditor != c.claim.debtor),
  .check "Die rechtlich bezeichnete neue Ehe oder Lebenspartnerschaft betrifft die unterhaltsberechtigte Person"
    (c.newUnion.parties.marriage != c.previous.parties.marriage && c.newUnion.parties.contains c.claim.creditor),
  fact revivalSource "Gepinnte Normen und gegebenenfalls maßgebliches Lebenspartnerschaftsrecht gelten für beide bezeichneten Beziehungen"
    c.currentBGBAndCorrespondingPartnershipRulesApply,
  c.previous.validlyEndedBy c.assessedAt,c.newUnion.validlyEndedBy c.assessedAt,
  (match c.newUnion.ground with
   | .death deceased => .check "Die Person, die den betreuungsbezogenen Unterhalt beansprucht, überlebte die Beendigung durch Tod"
      (deceased != c.claim.creditor)
   | _ => .top),
  (match c.previous.ending.time,c.newUnion.formation.time with
   | some previousEnd,some newStart =>
     if previousEnd == newStart then
       fact revivalSource "Die neue Beziehung wurde nach Auflösung der früheren innerhalb derselben Zeitmarke begründet"
         c.newUnionAfterPreviousEndingWithinSameTick
     else .check "Die neue Beziehung wurde nach Auflösung der früheren Beziehung begründet" (previousEnd < newStart)
   | _,_ => gap revivalSource "Auflösung der früheren und Begründung der neuen Beziehung sind rechtlich datiert"),
  match c.newUnion.ending.time with
  | some ending =>
    if ending == c.assessedAt then
      fact revivalSource "Die Prüfung berücksichtigt innerhalb dieser Marke den Eintritt der rechtlichen Auflösung der neuen Beziehung"
        c.assessmentIsAfterNewEndingWithinSameTick
    else .check "Der Prüfzeitpunkt liegt nach Auflösung der neuen Verbindung" (ending < c.assessedAt)
  | none => gap revivalSource "Die rechtlich maßgebliche spätere Auflösung ist zeitlich bestimmt"]

inductive AnalogousPeriod where
  | initial (endOfBasicPeriodFrom : Tick) (legallyCalculatedForThisBirth : Evidence)
  | extension (theApplicableChildOrParentRelatedFactorsWereConsidered : Evidence)
      (furtherChildcareMaintenanceFairForThisPortionNow : Evidence)
  | unknown
  deriving Repr

structure PartnershipCare where
  context : ClaimKey
  atTime : Tick
  child : String
  birth : Event
  childLegallyBelongsToTheEarlierPartnership : Evidence := .unknown
  claimantCaresForThisChild : Evidence := .unknown
  claimantEducatesThisChild : Evidence := .unknown
  ownMeansAreInsufficientInThisPortionBecauseOfCare : Evidence := .unknown
  period : AnalogousPeriod := .unknown
  deriving Repr

def PartnershipCare.ground (p : PartnershipCare) (c : Context) : Guard :=
  if c.previous.kind != .registeredPartnership || p.context != c.claim || p.atTime != c.assessedAt then
    gap revivalSource "Die entsprechende Betreuungsprüfung gehört zu genau diesem Rechtsverhältnis aus der früheren Lebenspartnerschaft"
  else .all [
    (match c.previous.ground with
     | .judicial reference =>
       if reference.isEmpty then gap revivalSource "Die gerichtliche Aufhebung dieser früheren Partnerschaft ist konkret bezeichnet" else .top
     | .death _ => .check "Der Tod eines Partners ist keine gerichtliche Aufhebung der früheren Lebenspartnerschaft nach § 16 LPartG" false
     | _ => gap revivalSource "Die frühere Lebenspartnerschaft wurde rechtlich im Sinne von § 16 LPartG aufgehoben"),
    .check "Das konkrete Kind ist in der früheren Lebenspartnerschaft zugeordnet und von beiden Personen verschieden"
      (!p.child.isEmpty && !c.previous.parties.contains p.child),
    p.birth.byCutoff revivalSource "Das Kind ist bei Prüfung des gegenwärtigen Betreuungsunterhalts geboren" p.atTime,
    fact revivalSource "Das bezeichnete Kind stammt rechtlich aus genau der früheren Lebenspartnerschaft"
      p.childLegallyBelongsToTheEarlierPartnership,
    .any [fact revivalSource "Die unterhaltsberechtigte Person pflegt dieses Kind" p.claimantCaresForThisChild,
      fact revivalSource "Die unterhaltsberechtigte Person erzieht dieses Kind" p.claimantEducatesThisChild],
    fact revivalSource "Die Unterhaltslücke in diesem Teil beruht rechtlich auf der konkret geprüften Betreuung"
      p.ownMeansAreInsufficientInThisPortionBecauseOfCare,
    match p.period with
    | .initial ends calculated => .all [
      fact revivalSource "Das Ende der Drei-Jahres-Grundzeit ist rechtlich für diese Geburt bestimmt" calculated,
      (match p.birth.time with
       | some date =>
         if calculated != .yes then .top
         else if ends ≤ date then
           fact revivalSource "Die bestätigte Grundzeit endet vor oder bei Geburt" .disputed
         else .check "Der aktuelle Betreuungsbedarf liegt innerhalb der Grundzeit" (p.atTime < ends)
       | none => gap revivalSource "Grundzeitende und Geburt sind rechtlich einander zugeordnet")]
    | .extension factors equitable => .all [
      fact revivalSource "Die rechtlich erheblichen kind- oder partnerschaftsbezogenen Billigkeitsfaktoren sind berücksichtigt" factors,
      fact revivalSource "Im konkret beanspruchten Betreuungsteil besteht im Prüfzeitpunkt eine rechtlich begründete Verlängerung" equitable]
    | .unknown => gap revivalSource "Gesetzlicher Mindestzeitraum oder konkrete billige Verlängerung sind geklärt"]

inductive CareProof where
  | accordingTo1570 (v : Review) (care : ChildCareReview)
  | analogousForFormerPartner (care : PartnershipCare)
  deriving Repr

def CareProof.ground (p : CareProof) (c : Context) : Guard :=
  match p with
  | .accordingTo1570 v care =>
    if c.previous.kind != .marriage || v.key != c.claim || v.claimedAt != c.assessedAt then
      gap revivalSource "Der Betreuungsunterhalt nach § 1570 gehört zum selben früheren Ehepaar und Prüfzeitpunkt"
    else if v.ruling.legallyEffectiveFinality.time != c.previous.ending.time then
      fact revivalSource "Die konkret zugeordnete Scheidung und die behauptete Auflösung der früheren Ehe sind unterschiedlich datiert" .disputed
    else .all [care.ground v,
      match c.previous.ground with
      | .judicial reference =>
        if reference == v.ruling.judgment then .top
        else gap revivalSource "Die bezeichnete frühere Scheidung und die tatsächliche § 1570-Akte betreffen denselben gerichtlichen Ausspruch"
      | .death _ => fact revivalSource "Die frühere Ehe ist laut Auflösungsakte durch Tod und laut Betreuungsakte durch Scheidung beendet" .disputed
      | _ => .top]
  | .analogousForFormerPartner care => care.ground c

def Context.revives (c : Context) (care : CareProof) : Guard := .all [c.scope,care.ground c]

structure Priority where
  sameCreditor : String
  laterKey : ClaimKey
  claimedAt : Tick
  independentlyEstablishedComparableLaterMaintenanceForThisPortion : Evidence := .unknown
  deriving Repr

def Priority.rankSource (c : Context) : String :=
  if c.previous.kind == .marriage && c.newUnion.kind == .marriage then spousesSource else partnersSource

def Priority.prefersLater (p : Priority) (c : Context) (care : CareProof) : Guard :=
  let source := Priority.rankSource c
  if p.sameCreditor != c.claim.creditor || p.laterKey.creditor != c.claim.creditor ||
      p.laterKey.marriage != c.newUnion.parties || p.claimedAt != c.assessedAt ||
      p.laterKey.portion != c.claim.portion || p.laterKey.proceeding.isEmpty then
    gap source "Die spätere Unterhaltspflicht betrifft dieselbe berechtigte Person und denselben konkret untersuchten Anspruchsteil"
  else .all [c.revives care,
    .check "Der behauptete Rang zwischen Verpflichteten betrifft zwei verschiedene Personen"
      (p.laterKey.debtor != c.claim.debtor),
    .check "Der spätere Unterhaltsverpflichtete ist die andere Person der später aufgelösten Beziehung"
      (c.newUnion.parties.contains p.laterKey.debtor && p.laterKey.debtor != p.sameCreditor),
    (match c.newUnion.ground with
     | .death deceased =>
       if deceased == p.laterKey.debtor then
         gap source "Die Rangfolge gegenüber einem Rechtsnachfolger des später verstorbenen Partners benötigt die zugeordnete Nachlassprüfung"
       else .top
     | _ => .top),
    fact source "Im bezeichneten Umfang ist die persönliche Unterhaltspflicht aus der später aufgelösten Beziehung rechtlich festgestellt"
      p.independentlyEstablishedComparableLaterMaintenanceForThisPortion]

def Context.rules (c : Context) (care : CareProof) (later : Option Priority := none) : List (Branch String) :=
  let time := some c.assessedAt
  let target := c.claim.portion
  [emit "maintenance-for-earlier-child-revives-after-qualified-new-union-ends" target
    "Nach Auflösung der neuen Ehe oder Lebenspartnerschaft kann die berechtigte Person wegen der Pflege oder Erziehung des Kindes aus der früheren Verbindung Betreuungsunterhalt verlangen."
    [revivalSource] (c.revives care) time] ++
  later.toList.map (fun p =>
    let source := Priority.rankSource c
    let anchors := if source == partnersSource then [partnersSource,spousesSource] else [spousesSource]
    emit "maintenance-priority-person-of-the-later-dissolved-union" target
      (p.laterKey.debtor ++ " haftet für den konkret vergleichbaren Unterhalt vor " ++ c.claim.debtor ++ ".")
      (anchors ++ [revivalSource]) (p.prefersLater c care) time)

end GermanLegalLean.BGB.PostDivorceReopening
