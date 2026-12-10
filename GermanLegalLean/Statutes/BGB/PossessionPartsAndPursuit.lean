import GermanLegalLean.Statutes.BGB.Possession
import GermanLegalLean.Statutes.BGB.PerformanceBreach

namespace GermanLegalLean.BGB.PossessionPartsAndPursuit

open AvoidanceGrounds (Moment Observation)
open Possession (Thing Interference ProtectionFacts ExtinctionFacts Remedy)
open PerformanceBreach (Record)

abbrev partsSource := "bgb.865.1.possessory-protection-for-spatially-bounded-part"
abbrev jointSource := "bgb.866.1.interpersonal-use-boundary-limits-possessory-protection"
abbrev pursuitSource := "bgb.867.1.search-and-removal-of-thing-on-anothers-land"
abbrev interveningSource := "bgb.867.1.intervening-taking-precludes-pursuit"
abbrev damageSource := "bgb.867.2.damage-caused-by-search-or-removal"
abbrev securitySource := "bgb.867.3.security-and-temporary-refusal-for-risk-of-damage"
abbrev dangerSource := "bgb.867.3.danger-of-delay-bars-refusal"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

private def emit (id subject result : String) (sources : List String) (guard : Guard)
    (time : Option Moment := none) : Branch String :=
  ⟨id,sources.eraseDups,subject,result,guard,if guard.established then time.bind (·.tick?) else none⟩

def sameTime (a b : Moment) : Bool := a.noLaterThan b && b.noLaterThan a

structure PartialPossession where
  whole : Thing
  part : Thing
  holder : String
  examinedAt : Moment
  extent : String
  spatiallyBoundedPartOfThisThing : Evidence := .unknown
  actualPossessionOfThisPart : Evidence := .unknown
  deriving Repr

def PartialPossession.qualified (p : PartialPossession) : Guard := .all [
  p.whole.identified,p.part.identified,
  .check "Teil und Gesamtsache sind verschieden bezeichnet und die räumliche Abgrenzung ist angegeben"
    (p.whole.id != p.part.id && !p.extent.isEmpty && !p.holder.isEmpty),
  fact partsSource "Der bezeichnete Teil gehört räumlich bestimmbar zu genau dieser Sache"
    p.spatiallyBoundedPartOfThisThing,
  fact partsSource "Die bezeichnete Person besitzt den räumlich bestimmten Teil im geprüften Zeitpunkt"
    p.actualPossessionOfThisPart]

def PartialPossession.forIncident (p : PartialPossession) (i : Interference) : Guard :=
  if p.part.id == i.thing.id && p.holder == i.holder &&
      i.event.when?.any (sameTime p.examinedAt) then p.qualified
  else gap partsSource "Teilbesitz ist für genau den betroffenen Bereich, Besitzer und Zeitpunkt der Beeinträchtigung zugeordnet"

def PartialPossession.scopeRule (p : PartialPossession) : Branch String :=
  emit "possession-spatial-part-covered-by-858-through-864" p.part.id
    s!"Für den Besitz an {p.extent} gelten zugunsten von {p.holder} die §§ 858 bis 864 BGB."
    [partsSource] p.qualified (some p.examinedAt)

def PartialPossession.remedy (p : PartialPossession) (f : ProtectionFacts) (remedy : Remedy) : Branch String :=
  let g := Possession.remedyOriginRule f remedy
  emit ("part-" ++ g.id) p.part.id
    s!"Der Anspruch auf {remedy.label} ist für den räumlich bezeichneten Teil begründet."
    (partsSource :: g.sources) (.all [p.forIncident f.incident,g.guard]) f.incident.event.when?

def PartialPossession.persisting (p : PartialPossession) (f : ExtinctionFacts) : Branch String :=
  let g := Possession.persistingClaimRule f
  emit "possession-spatial-part-remedy-persists" g.subject
    s!"Der Anspruch auf {f.remedy.label} für den räumlich bezeichneten Teil besteht fort."
    (partsSource :: g.sources) (.all [p.forIncident f.protection.incident,g.guard])

structure CoPossessionReview where
  thing : Thing
  claimant : String
  actor : String
  examinedAt : Moment
  claimantHeldJointPossession : Evidence := .unknown
  actorAlsoHeldThisJointPossession : Evidence := .unknown
  concernsOnlyInternalUseLimits : Evidence := .unknown
  deriving Repr

def CoPossessionReview.bound (c : CoPossessionReview) (i : Interference) : Guard :=
  if c.thing.id == i.thing.id && c.claimant == i.holder && c.actor == i.actor &&
      i.event.when?.any (sameTime c.examinedAt) then .all [
    c.thing.identified,
    .check "Anspruchsteller und anderer Beteiligter sind verschiedene Personen"
      (!c.claimant.isEmpty && !c.actor.isEmpty && c.claimant != c.actor),
    i.event.seen i.asOf "Konkrete Beeinträchtigung im gemeinsam oder allein betroffenen Bereich" [jointSource],
    fact jointSource "Der Anspruchsteller besaß gerade diese Sache gemeinschaftlich" c.claimantHeldJointPossession]
  else gap jointSource "Gebrauchsfrage und Mitbesitz sind genau dieser Sache, diesen Beteiligten und diesem Zeitpunkt zugeordnet"

def CoPossessionReview.useBoundaryBar (c : CoPossessionReview) (i : Interference) : Guard :=
  .all [c.bound i,
    fact jointSource "Der Handelnde gehört genau zu den Mitbesitzern dieser Sache"
      c.actorAlsoHeldThisJointPossession,
    i.isKind .disturbance [jointSource],
    fact jointSource "Die Störung betrifft im Verhältnis der Mitbesitzer allein die Grenzen des ihnen zustehenden Gebrauchs"
      c.concernsOnlyInternalUseLimits]

def CoPossessionReview.remedy (c : CoPossessionReview) (f : ProtectionFacts) (remedy : Remedy) : Branch String :=
  let base := Possession.remedyOriginRule f remedy
  emit ("joint-" ++ base.id) c.thing.id
    s!"Der Antrag auf {remedy.label} erfüllt die Besitzschutzvoraussetzungen auch bei der belegten Mitbesitzlage."
    (jointSource :: base.sources) (.all [c.bound f.incident,base.guard,.deny (c.useBoundaryBar f.incident)])
    f.incident.event.when?

def CoPossessionReview.exclusionRule (c : CoPossessionReview) (i : Interference) : Branch String :=
  emit "possession-no-protection-for-internal-use-boundary-only" c.thing.id
    "Für die bloße interne Gebrauchsgrenze zwischen den Mitbesitzern ist der Besitzschutz ausgeschlossen."
    [jointSource] (c.useBoundaryBar i) i.event.when?

structure InterveningTaking where
  pursuit : String
  thing : String
  taker : String
  taken : Observation := .unknown
  legallyEffectiveTakingOfPossession : Evidence := .unknown
  deriving Repr

structure PursuitCase where
  id : String
  thing : Thing
  parcel : Thing
  formerPossessor : String
  landHolder : String
  examinedAt : Moment
  arrival : Observation := .unknown
  thingLeftActualControlOfFormerPossessor : Evidence := .unknown
  parcelWasPossessedByAnotherWhenThingArrived : Evidence := .unknown
  actualPursuitLocation : Evidence := .unknown
  respondentPossessesLandAtReview : Evidence := .unknown
  taking : Record InterveningTaking := {}
  deriving Repr

def PursuitCase.identified (p : PursuitCase) : Guard := .all [
  p.thing.identified,p.parcel.identified,p.parcel.isKind .land pursuitSource,
  .check "Vorgang, verfolgte Sache, Grundstück und beteiligte Personen sind genau bezeichnet"
    (!p.id.isEmpty && p.thing.id != p.parcel.id && !p.formerPossessor.isEmpty &&
      !p.landHolder.isEmpty && p.formerPossessor != p.landHolder),
  p.arrival.seen p.examinedAt "Sache gelangte aus dem bisherigen Besitz auf genau dieses Grundstück" [pursuitSource],
  fact pursuitSource "Die Sache ist aus der tatsächlichen Gewalt der bezeichneten Person auf das Grundstück gelangt"
    p.thingLeftActualControlOfFormerPossessor,
  fact pursuitSource "Bei ihrem Eintreffen befand sich das Grundstück im Besitz eines anderen"
    p.parcelWasPossessedByAnotherWhenThingArrived]

def PursuitCase.interveningTaking (p : PursuitCase) : Guard :=
  p.taking.guard "Besitznahme an der verfolgten Sache inzwischen erfolgt" [interveningSource] fun t => .all [
    .check "Besitznahme betrifft gerade diese Sache und den bezeichneten Verfolgungsvorgang"
      (t.pursuit == p.id && t.thing == p.thing.id && !t.taker.isEmpty),
    t.taken.seen p.examinedAt "Konkrete Besitznahme liegt bis zum Prüfzeitpunkt" [interveningSource],
    match p.arrival.when?,t.taken.when? with
    | some arrived,some assumed =>
      if sameTime arrived assumed then
        gap interveningSource "Reihenfolge von Eintreffen und Besitznahme bei gleicher Zeitmarke"
      else .check "Inzwischen erfolgte Besitznahme liegt nach dem Eintreffen" (arrived.noLaterThan assumed)
    | _,_ => gap interveningSource "Reihenfolge von Eintreffen und Besitznahme ist festgestellt",
    fact interveningSource "Der bezeichnete Vorgang begründete tatsächlich Besitz an der Sache"
      t.legallyEffectiveTakingOfPossession]

def PursuitCase.atLocation (p : PursuitCase) : Guard := .all [
  p.identified,
  fact pursuitSource "Verfolgte Sache befindet sich bei der Prüfung auf genau diesem Grundstück" p.actualPursuitLocation,
  fact pursuitSource "Der in Anspruch Genommene besitzt dieses Grundstück beim Verlangen"
    p.respondentPossessesLandAtReview]

def PursuitCase.permissionOwed (p : PursuitCase) : Guard := .all [p.atLocation,.deny p.interveningTaking]

def PursuitCase.permissionRules (p : PursuitCase) : List (Branch String) := [
  emit "possession-pursuit-permission-to-search" p.thing.id
    s!"{p.landHolder} hat {p.formerPossessor} das Aufsuchen der Sache auf dem bezeichneten Grundstück zu gestatten."
    [pursuitSource] p.permissionOwed (some p.examinedAt),
  emit "possession-pursuit-permission-to-remove" p.thing.id
    s!"{p.landHolder} hat {p.formerPossessor} die Wegschaffung der Sache zu gestatten."
    [pursuitSource] p.permissionOwed (some p.examinedAt),
  emit "possession-pursuit-intervening-taking-bars-permission" p.thing.id
    "Die inzwischen erfolgte Besitznahme schließt die Gestattung nach § 867 Satz 1 BGB aus."
    [interveningSource] (.all [p.atLocation,p.interveningTaking]) (some p.examinedAt)]

inductive PursuitAction where
  | search | removal | other | unknown | disputed
  deriving Repr

structure PursuitDamage where
  pursuit : String
  thing : String
  parcel : String
  claimant : String
  acting : String
  action : PursuitAction
  actionOccurred : Observation := .unknown
  damageOccurred : Observation := .unknown
  claimantPossessedParcelAtAction : Evidence := .unknown
  actionWasThisLegallyQualifiedPursuit : Evidence := .unknown
  compensableDamageCausedByThatAction : Evidence := .unknown
  deriving Repr

def PursuitDamage.rightAtAction (d : PursuitDamage) (p : PursuitCase) : Guard :=
  let assigned := fact damageSource "Aufsuchung oder Wegschaffung ist dem konkreten Verfolgungsrecht zugeordnet"
    d.actionWasThisLegallyQualifiedPursuit
  match d.actionOccurred.when? with
  | none => assigned
  | some time =>
    let taken := {p with examinedAt := time}.interveningTaking
    if !taken.established then assigned
    else if p.taking.selected.any (fun t => t.taken.when?.any (sameTime time)) then
      .all [assigned, gap interveningSource "Besitznahme und Verfolgungshandlung sind bei gleicher Zeitmarke geordnet"]
    else if assigned.established then
      .fact "Die festgestellte Besitznahme vor der Handlung widerspricht dem Befund zum Fortbestand des Verfolgungsrechts"
        .disputed [damageSource,interveningSource]
    else .all [assigned,.deny taken]

def PursuitDamage.claim (d : PursuitDamage) (p : PursuitCase) : Guard := .all [
  p.identified,
  .check "Schaden, handelnde Person und Grundstücksbesitzer sind genau dem Verfolgungsvorgang zugeordnet"
    (d.pursuit == p.id && d.thing == p.thing.id && d.parcel == p.parcel.id &&
      d.claimant == p.landHolder && d.acting == p.formerPossessor),
  (match d.action with
    | .search | .removal => .top
    | .other => .bottom
    | .unknown => gap damageSource "Aufsuchen oder Wegschaffen als Schadensursache geprüft"
    | .disputed => fact damageSource "Betroffene Verfolgungshandlung streitig" .disputed),
  d.actionOccurred.seen p.examinedAt "Aufsuchung oder Wegschaffung ist erfolgt" [damageSource],
  d.damageOccurred.seen p.examinedAt "Der bezeichnete Schaden ist tatsächlich entstanden" [damageSource],
  (match p.arrival.when?,d.actionOccurred.when?,d.damageOccurred.when? with
    | some arrived,some action,some damage =>
      .check "Aufsuchung bzw. Wegschaffung liegt seit Eintreffen und spätestens bei der Schadensentstehung"
        (arrived.noLaterThan action && action.noLaterThan damage)
    | _,_,_ => gap damageSource "Eintreffen, Ausübung und Schadenseintritt sind zeitlich zugeordnet"),
  fact damageSource "Die ersatzberechtigte Person besaß das Grundstück bei der betreffenden Handlung"
    d.claimantPossessedParcelAtAction,
  d.rightAtAction p,
  fact damageSource "Die konkret zugeordnete Verfolgungshandlung hat den ersatzfähigen Schaden verursacht"
    d.compensableDamageCausedByThatAction]

def PursuitDamage.claimRule (d : PursuitDamage) (p : PursuitCase) : Branch String :=
  emit "possession-pursuit-compensable-damage-from-search-or-removal" d.claimant
    "Der Grundstücksbesitzer kann Ersatz des konkret durch Aufsuchung oder Wegschaffung entstandenen Schadens verlangen."
    [damageSource] (d.claim p) d.damageOccurred.when?

structure PursuitSecurity where
  pursuit : String
  thing : String
  parcel : String
  landHolder : String
  examinedAt : Moment
  damageFearedFromThisPursuit : Evidence := .unknown
  securityAlreadyProvided : Evidence := .unknown
  delayWouldBeDangerous : Evidence := .unknown
  deriving Repr

def PursuitSecurity.scope (s : PursuitSecurity) (p : PursuitCase) : Guard :=
  if s.pursuit == p.id && s.thing == p.thing.id && s.parcel == p.parcel.id &&
      s.landHolder == p.landHolder && sameTime s.examinedAt p.examinedAt then p.permissionOwed
  else gap securitySource "Sicherheitsprüfung betrifft genau diese Aufsuchung oder Wegschaffung am maßgeblichen Zeitpunkt"

def PursuitSecurity.requestBasis (s : PursuitSecurity) (p : PursuitCase) : Guard :=
  .all [s.scope p,
    fact securitySource "Durch die Aufsuchung oder Wegschaffung ist ein konkreter Schaden zu besorgen"
      s.damageFearedFromThisPursuit,
    .deny (fact securitySource "Die gebotene Sicherheit ist dem Grundstücksbesitzer bereits geleistet"
      s.securityAlreadyProvided)]

def PursuitSecurity.delayDanger (s : PursuitSecurity) : Guard :=
  fact dangerSource "Mit einem Aufschub der Gestattung ist Gefahr verbunden" s.delayWouldBeDangerous

def PursuitSecurity.mayWithhold (s : PursuitSecurity) (p : PursuitCase) : Guard :=
  .all [s.requestBasis p,.deny s.delayDanger]

def PursuitSecurity.findings (s : PursuitSecurity) (p : PursuitCase) : List (Branch String) := [
  emit "possession-pursuit-ground-for-requesting-security" s.landHolder
    "Die konkrete Schadensbesorgnis ist ein Grund, im Rahmen der Gestattung Sicherheit zu verlangen."
    [securitySource] (s.requestBasis p) (some s.examinedAt),
  emit "possession-pursuit-may-withhold-permission-until-security" s.landHolder
    "Der Grundstücksbesitzer kann die Gestattung bis zur Leistung der Sicherheit vorübergehend verweigern."
    [securitySource] (s.mayWithhold p) (some s.examinedAt),
  emit "possession-pursuit-danger-of-delay-bars-withholding" s.landHolder
    "Gefahr durch den Aufschub macht eine Verweigerung bis zur Sicherheitsleistung unzulässig."
    [dangerSource] (.all [s.requestBasis p,s.delayDanger]) (some s.examinedAt)]

namespace Examples

open Std.Time

private def stamp (day : Day.Ordinal) : Moment := ⟨PlainDate.ofYearMonthDayClip 2028 6 day,0⟩
private def building : Thing := ⟨"Gebäude am Park",.land⟩
private def room : Thing := ⟨"Werkstattraum 2",.other⟩
private def roomPossession : PartialPossession := ⟨building,room,"Nuri",stamp 8,"abgeschlossener Werkstattraum 2",.yes,.yes⟩
private def incident : Interference := ⟨room,roomPossession.holder,"Ekin",stamp 20,.occurred (stamp 8),.deprivation,.yes,.no,.no,.yes⟩
private def protection : ProtectionFacts := {
  incident
  opponentStillPossesses := .yes
  disturbancePersists := .yes
  ownPriorPossession := {defectRelation := .currentOpponent, faultyAgainstThisPerson := .no} }
private def expiration : ExtinctionFacts := ⟨protection,.restitution,"Wiedereinräumung W2",.ordinary .yes,[],.yes,[],.yes⟩
private def disturbance : ProtectionFacts := {protection with incident.kind := .disturbance}
private def shared : CoPossessionReview := ⟨room,roomPossession.holder,incident.actor,stamp 8,.yes,.yes,.yes⟩

private def thing : Thing := ⟨"Drachen mit Markierung 9",.movable⟩
private def pursuit : PursuitCase :=
  ⟨"Verfolgung D9",thing,building,"Nuri","Sascha",stamp 20,.occurred (stamp 9),.yes,.yes,.yes,.yes,⟨none,.yes⟩⟩
private def taking : InterveningTaking := ⟨pursuit.id,thing.id,"Jess",.occurred (stamp 10),.yes⟩
private def damage : PursuitDamage :=
  ⟨pursuit.id,thing.id,building.id,pursuit.landHolder,pursuit.formerPossessor,.removal,
    .occurred (stamp 11),.occurred (stamp 11),.yes,.yes,.yes⟩
private def security : PursuitSecurity :=
  ⟨pursuit.id,thing.id,building.id,pursuit.landHolder,pursuit.examinedAt,.yes,.no,.no⟩

private def unresolved (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem a_physically_delimited_part_has_protection_for_that_part_and_incident :
    roomPossession.scopeRule.guard.established && (roomPossession.remedy protection .restitution).guard.established &&
    (roomPossession.persisting expiration).guard.established &&
    ({roomPossession with spatiallyBoundedPartOfThisThing := .no}.scopeRule.guard).established false &&
    unresolved (roomPossession.remedy {protection with incident.thing := building} .restitution).guard &&
    unresolved ({roomPossession with examinedAt := stamp 9}.remedy protection .restitution).guard := by decide

theorem joint_possession_only_bars_the_internal_use_boundary_dispute :
    (shared.useBoundaryBar disturbance.incident).established &&
    (shared.remedy disturbance .removal).guard.established false &&
    ({shared with actorAlsoHeldThisJointPossession := .no}.remedy disturbance .removal).guard.established &&
    ({shared with concernsOnlyInternalUseLimits := .no}.remedy disturbance .removal).guard.established &&
    (shared.remedy protection .restitution).guard.established &&
    unresolved ({shared with actor := "andere Person"}.remedy disturbance .removal).guard := by decide

theorem pursuit_requires_a_known_location_of_another_without_intervening_taking :
    pursuit.permissionOwed.established &&
    {pursuit with taking := ⟨some taking,.yes⟩}.interveningTaking.established &&
    {pursuit with taking := ⟨some {taking with taker := pursuit.landHolder},.yes⟩}.permissionOwed.established false &&
    {pursuit with taking := ⟨some {taking with legallyEffectiveTakingOfPossession := .no},.yes⟩}.permissionOwed.established &&
    {pursuit with taking := ⟨some {taking with thing := "Andere Sache"},.yes⟩}.permissionOwed.established &&
    {pursuit with taking := ⟨some {taking with taken := .occurred (stamp 21)},.yes⟩}.permissionOwed.established &&
    unresolved {pursuit with taking := ⟨some {taking with taken := pursuit.arrival},.yes⟩}.permissionOwed &&
    unresolved {pursuit with taking := {}}.permissionOwed &&
    {pursuit with respondentPossessesLandAtReview := .no}.permissionOwed.established false := by decide

theorem compensable_damage_is_caused_by_the_particular_search_or_removal :
    (damage.claim {pursuit with actualPursuitLocation := .no}).established &&
    ({damage with action := .search}.claim pursuit).established &&
    ({damage with acting := "Andere Person"}.claim pursuit).established false &&
    ({damage with compensableDamageCausedByThatAction := .no}.claim pursuit).established false &&
    unresolved ({damage with compensableDamageCausedByThatAction := .unknown}.claim pursuit) := by decide

theorem the_action_time_is_decisive_when_prior_taking_conflicts_with_the_pursuit_right :
    let before := {pursuit with taking := ⟨some taking,.yes⟩}
    let same := {pursuit with taking := ⟨some {taking with taken := damage.actionOccurred},.yes⟩}
    let after := {pursuit with taking := ⟨some {taking with taken := .occurred (stamp 13)},.yes⟩}
    (damage.claim before).gaps.any (fun premise => premise.evidence == .disputed) &&
    unresolved (damage.claim same) &&
    (damage.claim after).established &&
    ({damage with actionWasThisLegallyQualifiedPursuit := .no}.claim before).established false := by decide

theorem temporary_refusal_requires_damage_risk_outstanding_security_and_no_danger_in_delay :
    (security.requestBasis pursuit).established && (security.mayWithhold pursuit).established &&
    ({security with delayWouldBeDangerous := .yes}.requestBasis pursuit).established &&
    ({security with delayWouldBeDangerous := .yes}.mayWithhold pursuit).established false &&
    ({security with securityAlreadyProvided := .yes}.mayWithhold pursuit).established false &&
    ({security with damageFearedFromThisPursuit := .no}.mayWithhold pursuit).established false &&
    unresolved ({security with delayWouldBeDangerous := .unknown}.mayWithhold pursuit) := by decide

private def demo (name description : String) (rows : List (Branch String)) : PackageCase :=
  ⟨"PPP-" ++ name,description,rows,(stamp 20).tick?,[],[]⟩

def cases : List PackageCase := [
  demo "DELIMITED-ROOM" "Ein abgeschlossener Werkstattraum wird seinem bisherigen Besitzer entzogen."
    [roomPossession.scopeRule,roomPossession.remedy protection .restitution,roomPossession.persisting expiration],
  demo "NO-SPATIAL-PART" "Eine rechnerische Beteiligung wird ohne räumlich abgegrenzten Besitz als Teilbesitz geltend gemacht."
    [{roomPossession with spatiallyBoundedPartOfThisThing := .no}.scopeRule],
  demo "ONLY-INTERNAL-USE" "Zwei Mitbesitzer streiten allein über die Nutzungszeiten des gemeinsam besessenen Raums."
    [shared.exclusionRule disturbance.incident,shared.remedy disturbance .removal],
  demo "OUTSIDE-INTERFERENCE" "Eine Person außerhalb des Kreises der Mitbesitzer stört den Besitz am gemeinsam besessenen Raum."
    (let review := {shared with actorAlsoHeldThisJointPossession := .no}
     [review.exclusionRule disturbance.incident,review.remedy disturbance .removal]),
  demo "DEPRIVATION-OF-JOINT-POSSESSION" "Ein Mitbesitzer entzieht dem anderen dauerhaft den Besitz an der Sache."
    [shared.exclusionRule incident,shared.remedy protection .restitution],
  demo "SEARCH-AND-REMOVAL" "Ein Drachen entgleitet und bleibt auf dem fremdbesessenen Grundstück. Die Aufnahme einer anderen Person ist ausgeschlossen."
    pursuit.permissionRules,
  demo "SUBSEQUENT-TAKING" "Eine andere Person nimmt den entglittenen Drachen auf dem Grundstück vor dem Verlangen rechtlich wirksam in Besitz."
    {pursuit with taking := ⟨some taking,.yes⟩}.permissionRules,
  demo "TAKING-HISTORY-OPEN" "Es ist noch nicht bekannt, ob jemand den entglittenen Drachen inzwischen in Besitz genommen hat."
    {pursuit with taking := {}}.permissionRules,
  demo "DAMAGE-IN-REMOVAL" "Das Wegschaffen des Drachens hat den Zaun beschädigt. Der Drachen ist inzwischen entfernt."
    [damage.claimRule {pursuit with actualPursuitLocation := .no}],
  demo "DAMAGE-UNRELATED-TO-REMOVAL" "Der Anspruch betrifft einen Schaden, der nicht durch die konkrete Verfolgungshandlung entstanden ist."
    [{damage with compensableDamageCausedByThatAction := .no}.claimRule pursuit],
  demo "TAKING-BEFORE-DAMAGE" "Die Besitznahme ist vor der schädigenden Handlung belegt. Zugleich weist die Akte das Verfolgungsrecht als fortbestehend aus."
    [damage.claimRule {pursuit with taking := ⟨some taking,.yes⟩}],
  demo "SECURITY-BEFORE-SEARCH" "Beim Aufsuchen ist ein konkreter Schaden zu besorgen. Sicherheit steht aus und Aufschub ist gefahrlos."
    (security.findings pursuit),
  demo "IMMINENT-DANGER-FROM-DELAY" "Aufschub erhöht die Gefahr eines gefährlichen Absturzes. Zugleich ist durch die Aufsuchung ein Schaden zu besorgen."
    ({security with delayWouldBeDangerous := .yes}.findings pursuit)]

end Examples

def package : Package :=
  ⟨"possession-parts-and-pursuit","Teilbesitz, Mitbesitz und Verfolgungsrecht (§§ 865–867 BGB)",Examples.cases⟩

end GermanLegalLean.BGB.PossessionPartsAndPursuit
