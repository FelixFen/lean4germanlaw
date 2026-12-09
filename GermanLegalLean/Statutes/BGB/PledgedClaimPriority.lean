import GermanLegalLean.Statutes.BGB.PledgedClaimCollection

namespace GermanLegalLean.BGB.PledgedClaimPriority

open AvoidanceGrounds (Moment Observation)
open PledgesOnRightsEstablishment (RightPledgeAt RightPledgeKey)
open PledgedClaimNotice (ClaimRelationship)
open PledgedClaimCollection (CollectionRequest)

abbrev prioritySource := "bgb.1290.1.only-prior-pledgee-may-collect-with-multiple-pledges"

private def premise (label : String) (value : Evidence) (refs : List String := [prioritySource]) : Guard := .fact label value refs
private def gap (label : String) (refs : List String := [prioritySource]) : Guard := premise label .unknown refs
private def sameMoment (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a
private def sameObservation (a b : Observation) : Bool :=
  match a, b with | .occurred x, .occurred y => sameMoment x y | _, _ => false
private def tick (o : Observation) : Option Tick := o.when?.bind Moment.tick?

private def matched (fits : Bool) (label : String) : Guard := if fits then .top else gap label

private def emit (id : String) (refs : List String) (subject result : String) (guard : Guard) (t : Option Tick) : Branch String :=
  ⟨id, refs.eraseDups, subject, result, guard, if guard.established then t else none⟩

structure CompetingPledge where
  position : RightPledgeAt
  overlapsTheIdentifiedCollectionPortion : Evidence := .unknown
  deriving Repr

inductive PairRank where
  | firstPrecedesSecond | secondPrecedesFirst | equallyRanked | unknown | disputed
  deriving BEq, Repr

structure RankFinding where
  first : RightPledgeKey
  second : RightPledgeKey
  portion : String
  atTime : Observation
  result : PairRank
  relativeRankLegallyDeterminedForThisPortion : Evidence := .unknown
  deriving Repr

structure Case where
  position : RightPledgeAt
  relationship : ClaimRelationship
  portion : String
  thisPortionIsWithinThisCaseOfPledgedClaim : Evidence := .unknown
  competitors : List CompetingPledge := []
  allPotentiallyOverlappingPositionsExamined : Evidence := .unknown
  ranks : List RankFinding := []
  deriving Repr

private def Case.scope (c : Case) : Guard := .all [
  c.position.guard [prioritySource], c.relationship.qualified c.position.right [prioritySource],
  .check "Der konkret geprüfte Einziehungsumfang der verpfändeten Forderung ist bezeichnet" !c.portion.isEmpty,
  premise "Der geprüfte Ausschnitt gehört zu dieser verpfändeten Forderung und zur Ausgangspfandposition"
    c.thisPortionIsWithinThisCaseOfPledgedClaim]

private def Case.completeness (c : Case) : Guard :=
  premise "Für den bezeichneten Zeitpunkt und Forderungsanteil sind sämtliche möglicherweise überlappenden Pfandrechte untersucht"
    (if c.allPotentiallyOverlappingPositionsExamined == .no then .unknown else c.allPotentiallyOverlappingPositionsExamined)

private def CompetingPledge.isActiveMember (r : CompetingPledge) (c : Case) : Evidence :=
  let p := r.position
  if p.key.id == c.position.key.id then
    if p.key == c.position.key && p.holder == c.position.holder &&
        sameObservation p.created c.position.created && sameObservation p.right.time c.position.right.time then .no
    else if sameObservation p.right.time c.position.right.time then .disputed else .unknown
  else if p.key.right != c.position.key.right then .no
  else if r.overlapsTheIdentifiedCollectionPortion == .no then .no
  else if r.overlapsTheIdentifiedCollectionPortion == .disputed then .disputed
  else if !sameObservation p.right.time c.position.right.time then .unknown
  else if p.exactPledgeExistsAndIsHeldForTheSameExtent == .disputed then .disputed
  else if p.exactPledgeExistsAndIsHeldForTheSameExtent == .no then .no
  else if p.exactPledgeExistsAndIsHeldForTheSameExtent == .yes &&
      (match p.created, p.right.time with | .occurred a, .occurred b => !a.noLaterThan b | _, _ => false) then .disputed
  else if (p.guard [prioritySource]).established && r.overlapsTheIdentifiedCollectionPortion == .yes then .yes
  else .unknown

private def Case.memberKeys (c : Case) : List RightPledgeKey :=
  (c.competitors.map (·.position.key)).eraseDups

private def Case.membership (c : Case) (key : RightPledgeKey) : Evidence :=
  let rows := c.competitors.filter (·.position.key == key)
  let results := rows.map (·.isActiveMember c)
  let enteredWithSameId := c.memberKeys.filter (·.id == key.id)
  let affirmative := rows.filter fun r => r.isActiveMember c == .yes
  let incompatible := affirmative.any fun x => affirmative.any fun y =>
    x.position.holder != y.position.holder || !sameObservation x.position.created y.position.created
  if results.contains .disputed ||
      (results.contains .yes && (results.contains .no || incompatible || enteredWithSameId.length > 1)) then
    .disputed
  else if results.contains .yes then .yes
  else if results.contains .unknown then .unknown
  else .no

private def Case.knownMembers (c : Case) : List RightPledgeKey :=
  c.memberKeys.filter (fun key => c.membership key == .yes)

private def Case.memberGuard (c : Case) (key : RightPledgeKey) : Guard :=
  premise s!"Ein weiteres Pfandrecht {key.subject} besteht zum Einziehungszeitpunkt und erfasst denselben Forderungsanteil"
    (c.membership key)

private def Case.hasSeveral (c : Case) : Guard :=
  let anyMember := Guard.any (c.memberKeys.map c.memberGuard)
  if anyMember.established then anyMember
  else if c.completeness.established then anyMember
  else .any [anyMember, gap "Ob weitere Pfandrechte am konkreten Forderungsanteil bestehen"]

private def PairRank.reversed : PairRank → PairRank
  | .firstPrecedesSecond => .secondPrecedesFirst
  | .secondPrecedesFirst => .firstPrecedesSecond
  | other => other

private def RankFinding.direction (r : RankFinding) (c : Case) (x y : RightPledgeKey) : PairRank :=
  if r.portion != c.portion || !sameObservation r.atTime c.position.right.time then .unknown
  else if !((r.first == x && r.second == y) || (r.first == y && r.second == x)) then .unknown
  else if r.relativeRankLegallyDeterminedForThisPortion == .disputed then .disputed
  else if r.relativeRankLegallyDeterminedForThisPortion != .yes then .unknown
  else if r.first == x then r.result else r.result.reversed

private def Case.orderBetween (c : Case) (x y : RightPledgeKey) : PairRank :=
  let directions := c.ranks.map (·.direction c x y)
  if directions.contains .disputed then .disputed
  else match (directions.filter (· != .unknown)).eraseDups with
    | [] => .unknown
    | [comparison] => comparison
    | _ => .disputed

private def Case.vertices (c : Case) : List RightPledgeKey := c.position.key :: c.knownMembers

private def Case.edges (c : Case) (relation : PairRank) : List (String × String) :=
  let vertices := c.vertices
  vertices.flatMap fun x => vertices.filterMap fun y =>
    if c.orderBetween x y == relation then some (x.id, y.id) else none

/-- Directed walks of exactly this many legally reviewed priority edges. -/
def Walk (edges : List (String × String)) (start finish : String) : Nat → Prop
  | 0 => start = finish
  | steps + 1 => ∃ next, (start, next) ∈ edges ∧ Walk edges next finish steps

def hasWalk (edges : List (String × String)) (start finish : String) : Nat → Bool
  | 0 => start == finish
  | steps + 1 => edges.any fun link => link.1 == start && hasWalk edges link.2 finish steps

theorem hasWalk_iff (edges : List (String × String)) (start finish : String) (steps : Nat) :
    hasWalk edges start finish steps = true ↔ Walk edges start finish steps := by
  induction steps generalizing start with
  | zero => simp [hasWalk, Walk]
  | succ steps previous =>
    simp only [hasWalk, Walk, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, previous]
    constructor
    · rintro ⟨⟨origin, next⟩, included, same, walk⟩
      change origin = start at same
      subst origin
      exact ⟨next, included, walk⟩
    · rintro ⟨next, included, walk⟩
      exact ⟨(start, next), included, rfl, walk⟩

/-- A shortest path between two reachable vertices has no repeated vertices. -/
private def Case.reachable (c : Case) (edges : List (String × String)) (start finish : String) : Bool :=
  (List.range c.vertices.length).any (hasWalk edges start finish)

/-- Equality can be used in either direction, but strict precedence requires
    at least one strict edge along the path. -/
private def Case.strictPath (c : Case) (start finish : String) : Bool :=
  let strict := c.edges .firstPrecedesSecond
  let edges := strict ++ c.edges .equallyRanked
  strict.any fun (origin, next) =>
    c.reachable edges start origin && c.reachable edges next finish

private def Case.cycle (c : Case) : Bool :=
  let edges := c.edges .firstPrecedesSecond
  edges.any fun (origin, next) => c.reachable edges next origin

private def Case.pairDiscrepancy (c : Case) : Bool :=
  let vertices := c.vertices
  (c.memberKeys.any fun key => c.membership key == .disputed) ||
    (vertices.any fun x => vertices.any fun y => x != y && c.orderBetween x y == .disputed) ||
    (c.edges .equallyRanked).any (fun (x, y) => x != y && c.strictPath y x)

private def Case.consistencyForApplication (c : Case) : Guard :=
  if c.pairDiscrepancy || c.cycle then
    premise "Für dieselbe Forderung und denselben Umfang sind Rangfolge oder Bestand konkurrierender Pfandrechte widersprüchlich" .disputed
  else .top

private def Case.rankAgainst (c : Case) (other : RightPledgeKey) : PairRank :=
  match c.orderBetween c.position.key other with
  | .unknown =>
    if c.strictPath c.position.key.id other.id then .firstPrecedesSecond
    else if c.strictPath other.id c.position.key.id then .secondPrecedesFirst
    else if c.reachable (c.edges .equallyRanked) c.position.key.id other.id then .equallyRanked
    else .unknown
  | rank => rank

private def Case.winsAgainst (c : Case) (other : RightPledgeKey) : Guard :=
  let decision := match c.rankAgainst other with
    | .firstPrecedesSecond => Evidence.yes
    | .secondPrecedesFirst | .equallyRanked => Evidence.no
    | .unknown => Evidence.unknown
    | .disputed => Evidence.disputed
  .any [.deny (c.memberGuard other),
    .all [c.memberGuard other, premise s!"Das geprüfte Pfandrecht geht {other.subject} für denselben Umfang im Rang vor" decision]]

private def Case.isClearlyBlockedBy (c : Case) (other : RightPledgeKey) : Guard :=
  let decision := match c.rankAgainst other with
    | .firstPrecedesSecond => Evidence.no
    | .secondPrecedesFirst | .equallyRanked => Evidence.yes
    | .unknown => Evidence.unknown
    | .disputed => Evidence.disputed
  .all [c.memberGuard other, premise s!"Das andere Pfandrecht {other.subject} ist dem geprüften Pfandrecht nicht nachrangig" decision]

private def Case.onlySenior (c : Case) : Guard :=
  .all [c.hasSeveral, c.completeness, .all (c.memberKeys.map c.winsAgainst)]

private def Case.blocked (c : Case) : Guard :=
  let known := Guard.any (c.memberKeys.map c.isClearlyBlockedBy)
  if known.established || c.completeness.established then known
  else .any [known, gap "Ein weiteres gleich- oder vorrangiges Pfandrecht in demselben Einziehungsumfang"]

def priorityRules (c : Case) : List (Branch String) :=
  let t := tick c.position.right.time
  let subject := c.position.key.subject ++ " · " ++ c.portion
  let coherent := Guard.all [c.scope, c.consistencyForApplication]
  [emit "1290-multiple-pledges-on-the-same-collection-portion" [prioritySource] subject
     "Für denselben Forderungsanteil bestehen mehrere Pfandrechte im Zeitpunkt der beabsichtigten Einziehung."
     (.all [c.scope, c.hasSeveral]) t,
   emit "1290-sole-priority-condition-for-collection-is-met" [prioritySource] subject
     "Der Pfandgläubiger erfüllt die besondere Rangvoraussetzung der Einziehung bei mehrfacher Verpfändung."
     (.all [coherent, c.onlySenior]) t,
   emit "1290-seniority-required-for-this-pledgee-is-excluded" [prioritySource] subject
     "Wenigstens ein anderes Pfandrecht im gleichen Forderungsumfang geht diesem Pfandrecht vor oder ist ihm gleichrangig. Der geprüfte Pfandgläubiger kann sich nicht auf die Einziehungsberechtigung des § 1290 stützen."
     (.all [coherent, c.blocked]) t,
   emit "1290-incompatible-rank-or-pledge-records" [prioritySource] subject
     "Für dieselbe Forderung, Teilposition und Zeit sind Rangfolge oder Bestand mehrfach und widersprüchlich belegt."
     (.all [c.scope, .check "Konkurrierende gerichtete Rangbefunde oder Bestandsangaben" c.pairDiscrepancy]) t,
   emit "1290-cycle-of-proved-priority-relationships" [prioritySource] subject
     "Die überprüften Rangdaten enthalten im betrachteten Forderungsanteil einen Vorrangzyklus."
     (.all [c.scope, .check "Positive Wege von einer Pfandposition zu ihr selbst" c.cycle]) t]

structure RankedCollection where
  priority : Case
  ordinary : PledgedClaimCollection.Case
  request : CollectionRequest
  requestConcernsPreciselyTheReviewedPortion : Evidence := .unknown
  deriving Repr

def rankedCollectionRule (r : RankedCollection) : Branch String :=
  let c := r.priority
  let base := match (PledgedClaimCollection.collectionRules r.ordinary r.request).find?
      (·.id == "1282-specific-collection-is-within-the-permitted-extent") with
    | some row => row.guard
    | none => gap "Berechtigung beim konkreten Einziehungsverlangen nach § 1282"
  let guard := Guard.all [c.scope, c.consistencyForApplication,
    matched (c.position.key == r.ordinary.pledge.key && c.position.holder == r.ordinary.pledge.holder &&
      c.relationship.creditor == r.ordinary.relationship.creditor && c.relationship.debtor == r.ordinary.relationship.debtor &&
      sameObservation c.position.created r.ordinary.pledge.created &&
      sameObservation c.position.right.time r.ordinary.pledge.right.time)
      "Pfandreife- und Rangprüfung betreffen dieselbe Pfandposition, dieselben Beteiligten und denselben Zeitpunkt",
    premise "Das Einziehungsverlangen hat den gleichen Forderungsumfang wie die Rangprüfung"
      r.requestConcernsPreciselyTheReviewedPortion,
    base, .any [.deny c.hasSeveral, c.onlySenior]]
  emit "1290-and-1282-identified-collection-meets-rank-and-general-requirements"
    [prioritySource, PledgedClaimCollection.collectionSource, PledgedClaimCollection.limitSource] r.request.id
    "Das bezeichnete Einziehungsverlangen erfüllt die geprüfte Rangvoraussetzung sowie die Voraussetzungen und Grenzen des § 1282."
    guard (tick r.request.atTime)

namespace Examples

open PledgedClaimCollection.Examples (mature lateTime limitedRequest)
open PledgeEnding.Examples (atDate)

private def otherPosition (id holder securedClaim : String) : CompetingPledge := {
  position := {mature.pledge with
    right.key := {mature.pledge.key with id, claim := securedClaim}
    holder
    created := atDate 5 28}
  overlapsTheIdentifiedCollectionPortion := .yes
}

private def second := otherPosition "Forderungspfand R2" "Pfandgläubiger Silva" "Kredit K81"
private def third := otherPosition "Forderungspfand R3" "Pfandgläubigerin Rena" "Kredit K83"
private def portion := "Zahlungsanspruch im gemeinsam gesicherten Ausschnitt"

private def ranking (x y : RightPledgeKey) (direction : PairRank := .firstPrecedesSecond) : RankFinding :=
  ⟨x,y,portion,lateTime,direction,.yes⟩

private def firstOverSecond := ranking mature.pledge.key second.position.key
private def secondOverThird := ranking second.position.key third.position.key

private def senior : Case :=
  ⟨mature.pledge,mature.relationship,portion,.yes,[second,third],.yes,[firstOverSecond,secondOverThird]⟩

private def junior : Case :=
  {senior with ranks := [ranking mature.pledge.key second.position.key .secondPrecedesFirst]}

private def equal : Case :=
  {senior with ranks := [ranking mature.pledge.key second.position.key .equallyRanked]}

private def incomplete : Case := {senior with allPotentiallyOverlappingPositionsExamined := .unknown}
private def single : Case := {senior with competitors := [], ranks := []}

private def unrelated : Case := {
  senior with
  competitors := [{second with position.right.key.right := "Eigenständige Forderung aus anderem Vertrag"}]
  ranks := []
}

private def cyclic : Case :=
  {senior with ranks := senior.ranks ++ [ranking third.position.key mature.pledge.key]}

private def contradictory : Case :=
  {senior with ranks := senior.ranks ++ [ranking mature.pledge.key third.position.key .equallyRanked]}

private def withTies : Case :=
  {senior with ranks := [ranking mature.pledge.key second.position.key .equallyRanked,
    ranking second.position.key third.position.key .equallyRanked]}

private def contradictoryThroughTies : Case :=
  {withTies with ranks := withTies.ranks ++ [ranking mature.pledge.key third.position.key]}

private def seniorViaTie : Case :=
  {senior with ranks := [firstOverSecond, ranking second.position.key third.position.key .equallyRanked]}

private def reviewedCollection (c : Case) : RankedCollection := ⟨c,mature,limitedRequest,.yes⟩

private def hasFinding (c : Case) (id : String) (polarity : Bool := true) : Bool :=
  (priorityRules c).any fun row => row.id == id && row.guard.established polarity

private def exclusiveId := "1290-sole-priority-condition-for-collection-is-met"
private def barId := "1290-seniority-required-for-this-pledgee-is-excluded"

set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

theorem priority_requires_all_overlapping_pledges_and_uses_proved_transitive_rank :
    hasFinding senior exclusiveId = true ∧
    hasFinding seniorViaTie exclusiveId = true ∧
    hasFinding incomplete exclusiveId = false ∧ hasFinding incomplete exclusiveId false = false ∧
    hasFinding unrelated exclusiveId false = true ∧
    hasFinding equal barId = true ∧
    hasFinding withTies barId = true ∧
    hasFinding {junior with allPotentiallyOverlappingPositionsExamined := .unknown} barId = true := by decide

theorem cycles_and_simultaneous_equal_and_strict_rank_keep_collection_open :
    hasFinding cyclic "1290-cycle-of-proved-priority-relationships" = true ∧
    hasFinding cyclic exclusiveId = false ∧ hasFinding cyclic barId = false ∧
    hasFinding contradictory "1290-incompatible-rank-or-pledge-records" = true ∧
    hasFinding contradictory exclusiveId = false ∧
    hasFinding contradictoryThroughTies "1290-incompatible-rank-or-pledge-records" = true ∧
    hasFinding contradictoryThroughTies exclusiveId = false ∧
    hasFinding contradictoryThroughTies barId = false := by decide

theorem rank_does_not_replace_maturity_or_the_limit_if_the_claim_is_monetary :
    let r := reviewedCollection senior
    let excessive := {r with request.requested := some ⟨50000,"Cent"⟩}
    let immaturity := {r with ordinary.readiness := {r.ordinary.readiness with
      hasNotReachedTheSection1228Paragraph2Conditions := .yes, mature := none}}
    let wrongRelationship := {r with ordinary.relationship.creditor := "Andere Forderungsgläubigerin"}
    (rankedCollectionRule r).supported = true ∧
    (rankedCollectionRule (reviewedCollection single)).supported = true ∧
    (rankedCollectionRule (reviewedCollection junior)).guard.established false = true ∧
    (rankedCollectionRule excessive).guard.established false = true ∧
    (rankedCollectionRule immaturity).guard.established false = true ∧
    (rankedCollectionRule wrongRelationship).supported = false := by decide

private def demo (id description : String) (c : Case) (collection : Bool := false) : PackageCase :=
  ⟨"CR-" ++ id,description,priorityRules c ++ (if collection then [rankedCollectionRule (reviewedCollection c)] else []),
    c.position.right.asOf.tick?,[],[]⟩

def cases : List PackageCase := [
  demo "FIRST-PRIORITY" "Drei Pfandrechte bestehen am selben Forderungsteil. Die belegte Rangfolge stellt die geprüfte Pfandposition an erste Stelle. Die Geldeinziehung liegt innerhalb des Betrags nach § 1282." senior true,
  demo "PRIOR-PLEDGEE-BLOCKS" "Ein anderes Pfandrecht am selben Forderungsteil geht nach dem Fallbefund vor." junior true,
  demo "EQUAL-PRIORITY-BLOCKS" "Ein anderes Pfandrecht besteht im selben Umfang und hat denselben Rang." equal,
  demo "UNEXAMINED-POTENTIAL-COMPETITORS" "Zwei nachrangige Pfandrechte sind geprüft. Ob weitere Pfandrechte am selben Ausschnitt bestehen, bleibt offen." incomplete,
  demo "OTHER-CLAIM-IRRELEVANT" "Die weitere Pfandakte weist ein Recht an einer anderen Forderung aus." unrelated,
  demo "CYCLIC-PRIORITY-RECORDS" "Die geprüften Rangbefunde drei gleichzeitig bestehender Positionen widersprechen einander durch einen Vorrangzyklus." cyclic,
  demo "STRICT-AND-EQUAL-RANK-CONFLICT" "Die nachgewiesene Vorrangkette und der gesonderte Gleichrangbefund betreffen dieselben Pfandrechte am selben Forderungsteil." contradictory,
  demo "TRANSITIVE-EQUAL-RANK-CONFLICT" "Die geprüfte Gleichrangkette verbindet zwei Pfandrechte, für die am selben Forderungsteil zugleich ein Vorrang bestätigt ist." contradictoryThroughTies,
  demo "SENIORITY-CARRIES-ACROSS-EQUAL-RANK" "Das geprüfte Pfandrecht geht einem anderen vor. Die übrigen Pfandrechte sind untereinander gleichrangig." seniorViaTie,
  demo "ONE-PLEDGE" "Die vollständige Bestandsprüfung weist nur ein Pfandrecht aus. Die konkrete Einziehung richtet sich im geprüften Ausschnitt nach § 1282." single true
]

end Examples

def package : Package :=
  ⟨"pledged-claim-priority","Einziehungsrang bei mehrfacher Forderungsverpfändung § 1290 BGB",Examples.cases⟩

end GermanLegalLean.BGB.PledgedClaimPriority
