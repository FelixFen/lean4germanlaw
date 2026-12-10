import GermanLegalLean.Statutes.BGB.KinshipAndParentage
import GermanLegalLean.Statutes.BGB.PaidBusinessManagement

namespace GermanLegalLean.BGB.ChildFamilyObligations

open KinshipAndParentage (Ancestry)
open PaidBusinessManagement (fact gap)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev assistanceSource := "bgb.1618.1.mutual-assistance-and-consideration"
abbrev servicesSource := "bgb.1619.1.appropriate-services-in-parental-household-and-business"
abbrev contributionSource := "bgb.1620.1.doubt-presumes-no-intent-to-seek-reimbursement"
abbrev majoritySource := "bgb.2.1.adult"
abbrev intentionSource := "bgb.133.1.actual-intention"

structure Pair where
  parent : String
  child : String
  deriving BEq, Repr

def Pair.identified (p : Pair) : Guard :=
  .check "Elternteil und Kind sind verschiedene identifizierte Personen"
    (!p.parent.isEmpty && !p.child.isEmpty && p.parent != p.child)

structure ParentageAt where
  pair : Pair
  atTime : Tick
  directPath : Ancestry
  deriving Repr

def ParentageAt.proves (p : ParentageAt) (pair : Pair) (atTime : Tick) (source : String) : Guard :=
  if p.pair != pair || p.atTime != atTime then
    gap source "Rechtliche Elternstellung für genau diese Personen am maßgeblichen Zeitpunkt"
  else .all [
    pair.identified,
    .check "Belegt wird ein unmittelbares Eltern-Kind-Verhältnis dieser beiden Personen"
      (p.directPath.descendant == pair.child && p.directPath.steps.length == 1 && p.directPath.ancestor == pair.parent),
    p.directPath.support source]

structure FamilyAt where
  pair : Pair
  atTime : Tick
  asOf : Tick
  applicableText : Evidence := .unknown
  parentage : Option ParentageAt := none
  deriving Repr

def FamilyAt.scope (c : FamilyAt) (source : String) : Guard := .all [
  c.pair.identified, .check "Maßgeblicher Lebenssachverhalt liegt spätestens am Bewertungszeitpunkt" (c.atTime ≤ c.asOf),
  fact source "Gepinnter BGB-Text gilt zur Zeit dieser Frage" c.applicableText]

def FamilyAt.parentOf (c : FamilyAt) (source : String) : Guard := .all [
  c.scope source,
  match c.parentage with
  | some p => p.proves c.pair c.atTime source
  | none => gap source "Beleg zum rechtlichen Eltern-Kind-Verhältnis"]

def emit (id subject text : String) (sources : List String) (test : Guard)
    (atTime : Tick) : Branch String :=
  ⟨"parent-child-" ++ id,sources,subject,text,test,if test.established then some atTime else none⟩

inductive FamilyDuty where
  | assistance | consideration
  deriving BEq, DecidableEq, Repr

def FamilyDuty.label : FamilyDuty → String
  | .assistance => "Beistand"
  | .consideration => "Rücksicht"

structure Duty where
  owing : String
  counterpart : String
  kind : FamilyDuty
  atTime : Tick
  deriving BEq, DecidableEq, Repr

def FamilyAt.positions (c : FamilyAt) : List Duty :=
  [⟨c.pair.parent,c.pair.child,.assistance,c.atTime⟩,
   ⟨c.pair.parent,c.pair.child,.consideration,c.atTime⟩,
   ⟨c.pair.child,c.pair.parent,.assistance,c.atTime⟩,
   ⟨c.pair.child,c.pair.parent,.consideration,c.atTime⟩]

def FamilyAt.duties (c : FamilyAt) : List Duty :=
  if (c.parentOf assistanceSource).established then c.positions else []

def FamilyAt.dutyFindings (c : FamilyAt) : List (Branch String) :=
  c.positions.zipIdx |>.map fun (d,index) =>
    emit (s!"1618-mutual-family-duty-{index + 1}") (s!"{d.owing} gegenüber {d.counterpart} · {d.kind.label}")
      (s!"{d.owing} schuldet {d.counterpart} {d.kind.label} nach § 1618 BGB.")
      [assistanceSource] (c.parentOf assistanceSource) d.atTime

structure HouseholdAt where
  pair : Pair
  household : String
  atTime : Tick
  childBelongsToTheParentalHousehold : Evidence := .unknown
  deriving Repr

def HouseholdAt.qualifies (h : HouseholdAt) (c : FamilyAt) (source : String) : Guard :=
  if h.pair != c.pair || h.atTime != c.atTime then
    gap source "Haushaltszugehörigkeit für dieses Kind, diesen Elternteil und den maßgeblichen Zeitpunkt"
  else .all [.check "Der elterliche Hausstand ist bezeichnet" !h.household.isEmpty,
    fact source "Das Kind gehört dem bezeichneten elterlichen Hausstand an" h.childBelongsToTheParentalHousehold]

structure RearingOrMaintenance where
  pair : Pair
  household : String
  atTime : Tick
  beingRaisedByTheParents : Evidence := .unknown
  beingMaintainedByTheParents : Evidence := .unknown
  deriving Repr

def RearingOrMaintenance.qualifies (u : RearingOrMaintenance) (c : FamilyAt) (h : HouseholdAt) : Guard :=
  if u.pair != c.pair || u.atTime != c.atTime || u.household != h.household then
    gap servicesSource "Erziehung oder Unterhalt dieses Kindes im geprüften elterlichen Hausstand"
  else .any [
    fact servicesSource "Das Kind wird von den Eltern erzogen" u.beingRaisedByTheParents,
    fact servicesSource "Das Kind wird von den Eltern unterhalten" u.beingMaintainedByTheParents]

inductive ServicePlace where
  | household (id : String) (taskBelongsToThisHousehold : Evidence)
  | business (id : String) (taskBelongsToThisParentsBusiness : Evidence)
  | outside (reviewed : Evidence)
  | unknown | disputed
  deriving Repr

def ServicePlace.qualifies (p : ServicePlace) (h : HouseholdAt) (site : String) : Guard :=
  match p with
  | .household id applicable => .all [
    .check "Dienst kommt dem genau bezeichneten elterlichen Hauswesen zugute"
      (!id.isEmpty && id == h.household && id == site),
    fact servicesSource "Diese Tätigkeit gehört zum elterlichen Hauswesen" applicable]
  | .business id applicable => .all [
    .check "Elterliches Geschäft ist mit identischer Bezeichnung im Leistungsumfang erfasst" (!id.isEmpty && id == site),
    fact servicesSource "Die konkrete Tätigkeit gehört zum Geschäft dieses Elternteils" applicable]
  | .outside reviewed =>
    if reviewed == .yes then fact servicesSource "Dienst betrifft einen anderen Rechtskreis" .no
    else fact servicesSource "Rechtliche Zuordnung des Dienstes zu Haushalt oder elterlichem Geschäft"
      (if reviewed == .disputed then .disputed else .unknown)
  | .unknown => gap servicesSource "Rechtliche Zuordnung des Dienstes zu Haushalt oder elterlichem Geschäft"
  | .disputed => fact servicesSource "Rechtliche Zuordnung der Dienstleistung zum elterlichen Haushalt oder Geschäft ist streitig" .disputed

structure ServiceKey where
  pair : Pair
  household : String
  site : String
  id : String
  service : String
  proposedAt : Tick
  deriving BEq, Repr

structure ProportionalService where
  key : ServiceKey
  appropriateToThisChildsStrength : Evidence := .unknown
  appropriateToThisChildsPositionInLife : Evidence := .unknown
  deriving Repr

def ProportionalService.qualifies (r : ProportionalService) (key : ServiceKey) : Guard :=
  if r.key != key then gap servicesSource "Kräfte und Lebensstellung für die genau bezeichneten Dienste"
  else .all [
    fact servicesSource "Gerade dieser Dienst entspricht den Kräften des Kindes" r.appropriateToThisChildsStrength,
    fact servicesSource "Gerade dieser Dienst entspricht seiner Lebensstellung" r.appropriateToThisChildsPositionInLife]

structure ServicePerformance where
  key : ServiceKey
  performed : Occurrence
  renderedExactlyThisService : Evidence := .unknown
  deriving Repr

structure ServiceReview where
  family : FamilyAt
  key : ServiceKey
  household : HouseholdAt
  dependency : RearingOrMaintenance
  place : ServicePlace
  proportionality : ProportionalService
  performance : Option ServicePerformance := none
  deriving Repr

def ServiceReview.owed (r : ServiceReview) : Guard := .all [
  r.family.parentOf servicesSource,
  .check "Dienst, Beteiligte, Hausstand und Bezugszeitpunkt gehören zusammen"
    (r.key.pair == r.family.pair && r.key.household == r.household.household &&
      r.key.proposedAt == r.family.atTime && !r.key.id.isEmpty && !r.key.service.isEmpty),
  r.household.qualifies r.family servicesSource,
  r.dependency.qualifies r.family r.household,
  r.place.qualifies r.household r.key.site,
  r.proportionality.qualifies r.key]

def ServiceReview.wasRendered (r : ServiceReview) : Guard :=
  match r.performance with
  | none => gap servicesSource "Tatsächliche Leistung bleibt offen"
  | some p =>
    if p.key != r.key then gap servicesSource "Tatsächliche Leistung genau dieser Dienste"
    else .all [
      .check "Leistungsereignis und Dienstleistungsgegenstand sind konkret bezeichnet"
        (!p.performed.name.isEmpty && !p.key.id.isEmpty),
      p.performed.observed r.family.asOf "Die bezeichnete Leistung des Kindes ist tatsächlich erfolgt" [servicesSource],
      fact servicesSource "Das Kind hat genau den bezeichneten Dienst erbracht" p.renderedExactlyThisService]

def ServiceReview.findings (r : ServiceReview) : List (Branch String) := [
  emit "1619-services-are-owed" (s!"{r.key.pair.child} · {r.key.service} · {r.key.pair.parent}")
    "Im konkret geprüften Umfang schuldet das Kind dem Elternteil diese Dienste."
    [servicesSource] r.owed r.family.atTime,
  emit "1619-the-owed-service-was-actually-performed" (s!"{r.key.id} · {r.key.service}")
    "Die konkret nach § 1619 geschuldeten Dienste sind durch einen gesondert belegten Leistungsvorgang erbracht worden."
    [servicesSource] (.all [r.owed,r.wasRendered]) (r.performance.map (·.performed.atTime) |>.getD r.family.atTime)]

structure HouseholdContributionKey where
  pair : Pair
  household : String
  id : String
  item : String
  deriving BEq, Repr

inductive ContributionMethod where
  | paysExpense (isActualExpenditure : Evidence)
  | handsOverToParent (isActualTransferForUse : Evidence)
  | unknown | disputed
  deriving Repr

def ContributionMethod.qualifies : ContributionMethod → Guard
  | .paysExpense proof => fact contributionSource "Kind hat die bezeichnete Aufwendung tatsächlich gemacht" proof
  | .handsOverToParent proof => fact contributionSource "Kind hat den bezeichneten Gegenstand dem Elternteil tatsächlich überlassen" proof
  | .unknown => gap contributionSource "Aufwendung oder Überlassung für die Haushaltskosten"
  | .disputed => fact contributionSource "Art der tatsächlich erbrachten Haushaltsleistung ist streitig" .disputed

inductive ReimbursementIntent where
  | intendsRecovery (proved : Evidence)
  | lacksRecoveryIntent (proved : Evidence)
  | doubtAfterInterpretation (proved : Evidence)
  | unreviewed | disputed
  deriving Repr

structure IntentReview where
  key : HouseholdContributionKey
  eventName : String
  contributionTime : Tick
  reviewedAt : Tick
  finding : ReimbursementIntent
  deriving Repr

def ReimbursementIntent.doubt : ReimbursementIntent → Evidence
  | .doubtAfterInterpretation e => e
  | .intendsRecovery .yes | .lacksRecoveryIntent .yes => .no
  | .intendsRecovery .disputed | .lacksRecoveryIntent .disputed | .disputed => .disputed
  | _ => .unknown

structure HouseholdContribution where
  family : FamilyAt
  key : HouseholdContributionKey
  household : HouseholdAt
  event : Occurrence
  completedYears : Datum Nat
  method : ContributionMethod
  fromThisChildsOwnAssets : Evidence := .unknown
  specificallyToPayThisHouseholdsCosts : Evidence := .unknown
  intent : Option IntentReview := none
  deriving Repr

def HouseholdContribution.adult (c : HouseholdContribution) : Guard :=
  match c.completedYears with
  | .found age => .all [
    fact majoritySource (s!"Vollendetes Lebensalter dieses Kindes bei der Aufwendung oder Überlassung ist mit {age} vorgegeben") .yes,
    .check "Das Kind hatte das 18. Lebensjahr am maßgeblichen Zeitpunkt vollendet" (age ≥ 18)]
  | .unknown => gap majoritySource "Vollendetes Lebensalter des Kindes gerade zum Leistungszeitpunkt"
  | .disputed => fact majoritySource "Vollendetes Lebensalter des Kindes gerade zum Leistungszeitpunkt ist streitig" .disputed

def HouseholdContribution.qualifies (c : HouseholdContribution) : Guard := .all [
  c.family.parentOf contributionSource,
  c.household.qualifies c.family contributionSource,
  .check "Gegenstand, Leistung und Zeit betreffen den bezeichneten Haushalt zwischen diesen Personen"
    (c.key.pair == c.family.pair && c.key.household == c.household.household &&
      !c.key.id.isEmpty && !c.key.item.isEmpty && !c.event.name.isEmpty && c.event.atTime == c.family.atTime),
  c.event.observed c.family.asOf "Zeit der konkreten Leistung an den elterlichen Haushalt ist belegt" [contributionSource],
  c.adult, c.method.qualifies,
  fact contributionSource "Der Aufwand oder die Überlassung stammt aus dem eigenen Vermögen dieses Kindes" c.fromThisChildsOwnAssets,
  fact contributionSource "Leistungszweck war die Deckung der Kosten dieses elterlichen Haushalts" c.specificallyToPayThisHouseholdsCosts]

def HouseholdContribution.interpretation (c : HouseholdContribution) : Guard :=
  match c.intent with
  | none => gap intentionSource "Ersatzabsicht ist für die bezeichnete Haushaltsleistung konkret auszulegen"
  | some p =>
    if p.key != c.key || p.eventName != c.event.name || p.contributionTime != c.event.atTime then
      gap intentionSource "Ersatzabsicht bei genau dieser Haushaltsleistung"
    else .all [
      .check "Auslegungsprüfung liegt zwischen Leistungszeit und Bewertungszeit"
        (c.event.atTime ≤ p.reviewedAt && p.reviewedAt ≤ c.family.asOf),
      fact intentionSource "Nach der konkreten Auslegung verbleiben Zweifel an der Absicht, Ersatz zu verlangen" p.finding.doubt]

def HouseholdContribution.presumedNoReimbursementIntent (c : HouseholdContribution) : Guard :=
  .all [c.qualifies,c.interpretation]

def HouseholdContribution.findings (c : HouseholdContribution) : List (Branch String) := [
  emit "1620-confirmed-household-contribution" (s!"{c.key.household} · {c.key.item}")
    "Das volljährige Kind hat zur Deckung der Haushaltskosten eine Aufwendung oder Überlassung aus eigenem Vermögen erbracht."
    [contributionSource,majoritySource] c.qualifies c.event.atTime,
  emit "1620-in-doubt-no-intention-to-seek-reimbursement" (s!"{c.key.id} · {c.key.item}")
    "Im konkret festgestellten Zweifel wird fehlende Ersatzabsicht bei der bezeichneten Haushaltsleistung vermutet."
    [contributionSource,intentionSource,majoritySource] c.presumedNoReimbursementIntent c.event.atTime]

end GermanLegalLean.BGB.ChildFamilyObligations
