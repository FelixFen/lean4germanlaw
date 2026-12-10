import GermanLegalLean.Statutes.BGB.LeaseNoticeEvidence
import GermanLegalLean.Statutes.BGB.Obligations
import GermanLegalLean.Statutes.BGB.PerformanceBreach
import Std.Internal.Rat

namespace GermanLegalLean.BGB.PublicReward

open Std.Internal (Rat mkRat)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open LeaseNoticeEvidence (Access)

abbrev promiseSource := "bgb.657.1.publicly-announced-reward-for-act-or-result"
abbrev independentSource := "bgb.657.1.reward-even-without-reliance-on-announcement"
abbrev untilActionSource := "bgb.658.1.1.revocation-only-before-performance"
abbrev sameWaySource := "bgb.658.1.2.revocation-publicised-in-the-same-way"
abbrev specialNoticeSource := "bgb.658.1.2.revocation-by-specific-notice"
abbrev expressWaiverSource := "bgb.658.2.1.waiver-of-revocability-in-announcement"
abbrev fixedTimeSource := "bgb.658.2.1.performance-deadline-indicates-waiver-in-doubt"

private def fact (source label : String) (e : Evidence) : Guard := .fact label e [source]
private def gap (source label : String) : Guard := fact source label .unknown

inductive Reward where
  | money (euroCents : Datum Nat)
  | item (object : String) (divisible : Evidence)
  | unknown | disputed
  deriving Repr

def Reward.specified (r : Reward) (source : String) : Guard :=
  match r with
  | .money cents => cents.checked "Bezeichneter Geldbetrag der Belohnung" [source]
      (fun value => .check "Die ausdrücklich ausgesetzte Belohnung hat einen positiven Geldbetrag" (0 < value))
  | .item object _ => .check "Der bestimmte Gegenstand der ausgesetzten Belohnung ist bezeichnet" !object.isEmpty
  | .unknown => gap source "Inhalt der konkret ausgesetzten Belohnung"
  | .disputed => fact source "Inhalt der Belohnung ist streitig" .disputed

def Reward.divisibility (r : Reward) (source : String) : Guard :=
  match r with
  | .money _ => fact source "Die Geldbelohnung kann dem Grunde nach in Anteile aufgeteilt werden" .yes
  | .item _ divisible => fact source "Die bezeichnete Belohnung ist wegen ihrer Beschaffenheit teilbar" divisible
  | .unknown => gap source "Teilbarkeit der konkret ausgesetzten Belohnung"
  | .disputed => fact source "Teilbarkeit der Belohnung ist streitig" .disputed

def Reward.monetaryFraction (r : Reward) (fraction : Rat) : Option Rat :=
  match r with
  | .money cents => cents.value?.map (fun value => mkRat (Int.ofNat value) 1 * fraction)
  | _ => none

inductive RequiredPerformance where
  | act (description : String)
  | result (description : String)
  deriving Repr

def RequiredPerformance.identity : RequiredPerformance → String
  | .act description | .result description => description

inductive Waiver where
  | explicit (legallyEffectivePromiseOfIrrevocability : Evidence)
  | contrary (legallyEffectiveReservation : Evidence)
  | doubt (afterInterpretationStillInDoubt : Evidence)
  | noWaiver (allRelevantGroundsExamined : Evidence)
  | unknown | disputed
  deriving Repr

structure Announcement where
  id : String
  issuer : String
  published : Occurrence
  manner : String
  task : RequiredPerformance
  reward : Reward
  legalVersionApplies : Evidence := .unknown
  actuallyAndEffectivelyMadePublic : Evidence := .unknown
  promisesRewardForExactlyThisPerformance : Evidence := .unknown
  requiresOnlyOneRecipient : Evidence := .unknown
  latestPerformance : Datum (Option Tick) := .unknown
  validPeriodAssignedForThisTask : Evidence := .unknown
  waiver : Waiver := .unknown
  deriving Repr

def Announcement.applies (a : Announcement) (asOf : Tick) : Guard := .all [
  .check "Auslobung, auslobende Person, öffentliche Bekanntmachung und bezeichnete Handlung sind bestimmt"
    (!a.id.isEmpty && !a.issuer.isEmpty && !a.published.name.isEmpty && !a.manner.isEmpty && !a.task.identity.isEmpty),
  a.published.observed asOf "Auslobung wurde öffentlich bekannt gemacht" [promiseSource],
  fact promiseSource "Die gepinnte Normfassung ist für diese Auslobung anwendbar" a.legalVersionApplies,
  fact promiseSource "Die bezeichnete Auslobung ist tatsächlich und rechtlich öffentlich bekannt gemacht worden"
    a.actuallyAndEffectivelyMadePublic,
  fact promiseSource "Wortlaut und Inhalt setzen die Belohnung für genau diese Handlung oder dieses Ergebnis aus"
    a.promisesRewardForExactlyThisPerformance,
  a.reward.specified promiseSource]

def Announcement.timeSatisfies (a : Announcement) (when : Tick) : Guard :=
  a.latestPerformance.checked "Rechtlich bestimmte zeitliche Vorgabe der konkreten Auslobung" [promiseSource] fun
    | none => .top
    | some ending => .all [
      fact promiseSource "Verwendete Frist und ihr Ende sind für diese Leistung rechtlich bestimmt"
        a.validPeriodAssignedForThisTask,
      .check "Vornahme oder Herbeiführung erfolgte bis zum rechtlich maßgeblichen Fristende" (when ≤ ending)]

def Announcement.waivesRevocation (a : Announcement) (asOf : Tick) : Guard := .all [
  a.applies asOf,
  match a.waiver with
  | .explicit effective =>
    fact expressWaiverSource "Die Auslobung enthält einen rechtlich wirksamen Verzicht auf ihre Widerruflichkeit" effective
  | .contrary effective =>
    fact expressWaiverSource "Die Auslobung verbleibt auch nach Prüfung der Verzichtsgründe widerruflich" (absentEvidence effective)
  | .doubt stillInDoubt => .all [
    fact fixedTimeSource "Die Auslegung ergibt keine eindeutige Regelung und die gesetzliche Zweifelsregel greift" stillInDoubt,
    a.latestPerformance.checked "Frist für die Vornahme genau der ausgelobten Handlung" [fixedTimeSource] fun
      | some _ => fact fixedTimeSource "Eine wirksame Leistungsfrist ist in der öffentlichen Auslobung bestimmt"
          a.validPeriodAssignedForThisTask
      | none => .check "Eine Leistungsfrist, aus der das Gesetz einen Verzicht folgert, ist tatsächlich bestimmt" false]
  | .noWaiver closed =>
    fact expressWaiverSource "Ausdrücklicher oder im Zweifel aus einer Frist folgender Verzicht liegt vor" (absentEvidence closed)
  | .unknown => gap expressWaiverSource "Erklärter Verzicht oder Voraussetzungen der Zweifelsregel beim Leistungszeitraum"
  | .disputed => fact expressWaiverSource "Verzicht auf die Widerruflichkeit ist streitig" .disputed]

structure Completion where
  announcement : String
  person : String
  actOrResult : String
  performed : Occurrence
  legallyIsExactlyTheAnnouncedPerformance : Evidence := .unknown
  independentlyPerformed : Evidence := .unknown
  awarenessOfAndRelianceOnPublicPromise : Evidence := .unknown
  performedAfterAnnouncementAtSameTime : Evidence := .unknown
  pastPerformanceLegallyCoveredByThisAnnouncement : Evidence := .unknown
  deriving Repr

def Completion.satisfies (c : Completion) (a : Announcement) (asOf : Tick) : Guard := .all [
  a.applies asOf,
  .check "Vornahme ist der bezeichneten Auslobung, Person und genau ihrem Leistungsgegenstand zugeordnet"
    (c.announcement == a.id && c.actOrResult == a.task.identity && !c.person.isEmpty && !c.performed.name.isEmpty),
  c.performed.observed asOf "Die bezeichnete Handlung oder das Ergebnis ist tatsächlich erfolgt" [promiseSource],
  if c.performed.name == a.published.name then
    fact promiseSource "Bekanntmachung und Ausführung sind derselben Ereigniskennung zugeordnet" .disputed
  else if c.performed.atTime == a.published.atTime then
    fact promiseSource "Die getrennte Vornahme erfolgte bei gleicher Zeitmarke nach der Bekanntmachung"
      c.performedAfterAnnouncementAtSameTime
  else if c.performed.atTime < a.published.atTime then
    fact promiseSource "Die Auslobung erfasst nach gesonderter rechtlicher Beurteilung genau diese frühere Vornahme"
      c.pastPerformanceLegallyCoveredByThisAnnouncement
  else .top,
  a.timeSatisfies c.performed.atTime,
  fact promiseSource "Der konkrete Vorgang erfüllte gerade die öffentlich bestimmte Leistung oder den bestimmten Erfolg"
    c.legallyIsExactlyTheAnnouncedPerformance,
  fact independentSource "Ausführung in Kenntnis oder im Hinblick auf die Auslobung ist für diese Vorschrift keine Voraussetzung" .yes]

inductive RevocationRoute where
  | public (manner : String) (published : Occurrence) (sameModeAfterLegalAssessment : Evidence)
  | particular (individual : String) (issued : Occurrence) (access : Option Access)
  | unknown | disputed
  deriving Repr

structure Revocation where
  announcement : String
  issuer : String
  expresslyRevokesThisReward : Evidence := .unknown
  route : RevocationRoute
  effectiveBeforeActionAtSameTime : Evidence := .unknown
  effectiveAfterAnnouncementAtSameTime : Evidence := .unknown
  deriving Repr

private def ordered (source label : String) (older newer : Tick) (withSameTick : Evidence) : Guard :=
  if older == newer then fact source (label ++ " bei gleicher Zeitmarke") withSameTick
  else .check label (older < newer)

def RevocationRoute.effectiveTime (route : RevocationRoute) (a : Announcement) (c : Completion)
    (asOf : Tick) : Guard × Option Tick :=
  match route with
  | .public manner announced legallySame =>
    let g := Guard.all [
      .check "Widerrufsweise und Bekanntmachungsereignis sind bezeichnet" (!manner.isEmpty && !announced.name.isEmpty),
      announced.observed asOf "Der Widerruf wurde tatsächlich öffentlich bekannt gemacht" [sameWaySource],
      fact sameWaySource "Die öffentliche Widerrufserklärung erfolgte nach rechtlicher Prüfung in derselben Weise wie die Auslobung"
        legallySame,
      if announced.name == a.published.name || announced.name == c.performed.name then
        fact sameWaySource "Bekanntmachung des Widerrufs ist mit einem eigenen zeitlichen Vorgang bezeichnet" .disputed else .top]
    (g,if g.established then some announced.atTime else none)
  | .particular individual issued access =>
    let (received,when) := Access.recorded access issued.name individual asOf specialNoticeSource
    let issuedStamp := match access with
      | some (.assessed assessed) => some assessed.stamp
      | some (.fromReceipt record) => record.toStamp? issued.name individual
      | none => none
    let g := Guard.all [
      .check "Besondere Widerrufsmitteilung betrifft gerade den Konkurrenten, dessen Leistung geprüft wird"
        (individual == c.person && !issued.name.isEmpty),
      issued.observed asOf "Konkrete besondere Mitteilung des Widerrufs wurde abgegeben" [specialNoticeSource],
      if issued.name == a.published.name || issued.name == c.performed.name then
        fact specialNoticeSource "Besondere Widerrufsmitteilung trägt dieselbe Kennung wie Bekanntmachung oder Vornahme" .disputed
      else .top,
      received,
      match issuedStamp with
      | some stamp =>
        if stamp.madeAt == issued.atTime then .top
        else fact specialNoticeSource "Zugangsbeleg und Mitteilung nennen verschiedene Abgabezeitpunkte" .disputed
      | none => gap specialNoticeSource "Der Zugang ist zeitlich genau dieser Mitteilung zugeordnet",
      match when with
      | none => gap specialNoticeSource "Wirksamer Zugangszeitpunkt der besonderen Mitteilung"
      | some seen => .check "Zugang der Mitteilung liegt bei oder nach ihrer Abgabe" (issued.atTime ≤ seen)]
    (g,if g.established then when else none)
  | .unknown => (gap untilActionSource "Gesetzlich vorgesehene Art des Widerrufs",none)
  | .disputed => (fact untilActionSource "Wirksame Art des Widerrufs ist streitig" .disputed,none)

def Revocation.effectiveAgainst (r : Revocation) (a : Announcement) (c : Completion) (asOf : Tick) : Guard :=
  let (form,atTime) := r.route.effectiveTime a c asOf
  .all [
    a.applies asOf,
    .check "Widerruf ist für die konkrete Auslobung beim richtigen Auslobenden erklärt"
      (r.announcement == a.id && r.issuer == a.issuer && c.announcement == a.id),
    fact untilActionSource "Der Auslobende widerruft mit dieser Erklärung gerade das bezeichnete Belohnungsversprechen"
      r.expresslyRevokesThisReward,
    form,.deny (a.waivesRevocation asOf),
    match atTime with
    | none => gap untilActionSource "Der Widerrufszeitpunkt ist rechtlich festgestellt"
    | some effective => .all [
      ordered untilActionSource "Der Widerruf wird nach der Bekanntmachung wirksam" a.published.atTime effective
        r.effectiveAfterAnnouncementAtSameTime,
      ordered untilActionSource "Wirksamer Widerruf liegt vor der Vornahme der Handlung" effective c.performed.atTime
        r.effectiveBeforeActionAtSameTime]]

structure RevocationFile where
  announcement : String
  notices : List Revocation := []
  allRelevantRevocationsCheckedThrough : Datum Tick := .unknown
  completeForThisPersonAndTask : Evidence := .unknown
  deriving Repr

def RevocationFile.effective (f : RevocationFile) (a : Announcement) (c : Completion) (asOf : Tick) : Guard :=
  if f.announcement != a.id then gap untilActionSource "Widerrufsakte gehört genau zur bezeichneten Auslobung"
  else
    let closed := Guard.all [f.allRelevantRevocationsCheckedThrough.checked "Zeitliche Vollständigkeit der konkreten Widerrufsakte"
      [untilActionSource] (fun last => .check "Akte ist bis zur Vornahme vollständig geprüft" (c.performed.atTime ≤ last && last ≤ asOf)),
      fact untilActionSource "Alle für diese Person einschlägigen Widerrufe sind erfasst" f.completeForThisPersonAndTask]
    let other := if closed.established then .no else .unknown
    .all [.deny (a.waivesRevocation asOf),.any [
      .any (f.notices.map fun notice => notice.effectiveAgainst a c asOf),
      fact untilActionSource "Ein weiterer bis zur Vornahme wirksamer Widerruf für diese Person ist belegt" other]]

def Completion.qualifies (c : Completion) (a : Announcement) (f : RevocationFile) (asOf : Tick) : Guard := .all [
  c.satisfies a asOf,
  .deny (f.effective a c asOf)]

end GermanLegalLean.BGB.PublicReward
