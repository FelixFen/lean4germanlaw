import GermanLegalLean.Statutes.BGB.PostDivorcePerformance
import GermanLegalLean.Statutes.BGB.PostDivorcePast

namespace GermanLegalLean.BGB.PostDivorceEnding

open FamilySupport
open PostDivorceCare (ClaimKey Review)
open PostDivorcePerformance (ClaimEnding MaintenanceMonth)

abbrev remarriageSource := "bgb.1586.1.1.extinction-on-the-creditors-remarriage"
abbrev partnershipSource := "bgb.1586.1.1.extinction-on-the-creditors-registered-partnership"
abbrev deathSource := "bgb.1586.1.1.extinction-on-the-creditors-death"
abbrev priorSource := "bgb.1586.2.1.past-performance-or-damages-survive"
abbrev monthSource := "bgb.1586.2.2.monthly-payment-due-at-the-ending-survives"

def ClaimEnding.reasonSource (a : ClaimEnding) : String :=
  match a.kind with
  | .remarriage .. => remarriageSource
  | .registeredPartnership .. => partnershipSource
  | .death _ => deathSource

structure Termination where
  cause : ClaimEnding
  rightStillExistedJustBeforeThisEvent : Evidence := .unknown
  currentReviewFollowsEndingWithinSameTick : Evidence := .unknown
  deriving Repr

def Termination.atEvent (a : Termination) (r : Review) : Guard := .all [
  a.cause.qualifies r (ClaimEnding.reasonSource a.cause),
  fact (ClaimEnding.reasonSource a.cause) "Genau dieser laufende Unterhaltsanspruch bestand unmittelbar vor dem bezeichneten Erlöschensereignis"
    a.rightStillExistedJustBeforeThisEvent]

def Termination.eventByMoment (a : Termination) (r : Review) : Guard := .all [
  a.cause.qualifies r (ClaimEnding.reasonSource a.cause),
  match a.cause.occurrence.time with
  | some date =>
    if date == r.claimedAt then
      fact (ClaimEnding.reasonSource a.cause)
        "Die Wirkung des Beendigungsereignisses ist spätestens am geprüften Punkt derselben Zeitmarke eingetreten"
        a.currentReviewFollowsEndingWithinSameTick
    else .check "Das Ereignis ist bis zur geprüften Unterhaltszeit eingetreten" (date < r.claimedAt)
  | none => gap (ClaimEnding.reasonSource a.cause) "Der für das Erlöschen maßgebliche Ereigniszeitpunkt steht fest"]

def Termination.byMoment (a : Termination) (r : Review) : Guard := .all [a.atEvent r,a.eventByMoment r]

structure PastAccrual where
  portion : ClaimKey
  historicalAmountAssessedAt : Tick
  remedy : PostDivorcePast.Relief
  conditionsOfTheAccruedRemedyAreSatisfied : Evidence := .unknown
  regulatedPastAssessment : Option PostDivorcePast.Assessment := none
  aroseBeforeEndingWithinSameTick : Evidence := .unknown
  deriving Repr

def PastAccrual.merits (p : PastAccrual) (r : Review) : Guard :=
  let direct := fact priorSource "Der frühere Erfüllungs- oder Schadensersatzanspruch ist für diesen Abschnitt gesondert rechtlich belegt"
      p.conditionsOfTheAccruedRemedyAreSatisfied
  match p.regulatedPastAssessment with
  | some history =>
    if history.relief != p.remedy then .any [direct,
      gap priorSource "Die § 1585b-Prüfung muss dieselbe Art des historischen Begehrens verwenden"]
    else
      let computed := history.recover {r with claimedAt := p.historicalAmountAssessedAt}
      if p.conditionsOfTheAccruedRemedyAreSatisfied == .disputed ||
          (direct.established false && computed.established) ||
          (direct.established && computed.established false) then
        fact priorSource "Die separate Feststellung und die zeitliche Prüfung des exakt gleichen früheren Anspruchs sind widersprüchlich" .disputed
      else if p.conditionsOfTheAccruedRemedyAreSatisfied == .unknown then computed
      else direct
  | none => direct

def PastAccrual.bound (p : PastAccrual) (r : Review) (a : Termination) : Guard :=
  if p.portion != r.key then gap priorSource "Die historische Erfüllungs- oder Ersatzposition gehört zu genau diesem erloschenen Stammrecht"
  else .all [a.eventByMoment r,
    (match a.cause.occurrence.time with
     | some date =>
       if date == p.historicalAmountAssessedAt then
         fact priorSource "Der historische Anspruch entstand innerhalb derselben Zeitmarke vor dem Erlöschensereignis"
           p.aroseBeforeEndingWithinSameTick
       else .check "Der konkret beanspruchte Unterhalt oder Ersatz betrifft einen früheren Zeitraum"
         (p.historicalAmountAssessedAt < date)
     | none => gap priorSource "Der frühere Zeitraum ist auf den maßgeblichen Eintritt des Erlöschens bezogen"),
    ({r with claimedAt := p.historicalAmountAssessedAt}.scope priorSource),
    p.merits r]

def Termination.keepsDueMonth (a : Termination) (r : Review) (m : MaintenanceMonth) : Guard := .all [
  a.eventByMoment r,
  match a.cause.occurrence.time with
  | some date => .all [
    m.qualifies {r with claimedAt := date} monthSource,
    if date == m.advanceDate then
      fact monthSource "Die Monatsrente war innerhalb derselben Zeitmarke beim Erlöschensereignis bereits fällig"
        a.cause.monthlyEntitlementAccruedBeforeEndingWithinSameTick
    else .check "Die qualifizierte monatliche Zahlung war bereits fällig, als der Anspruch erlosch" (m.advanceDate < date)]
  | none => gap monthSource "Die Monatsfälligkeit ist dem konkreten Erlöschenszeitpunkt zugeordnet"]

def Termination.dueMonthCents (a : Termination) (r : Review) (m : MaintenanceMonth) : Option Nat :=
  if (a.keepsDueMonth r m).established && m.monthlyAmountLegallyEstablished == .yes then m.settledMonthlyCents
  else none

def PastAccrual.remedyCode (p : PostDivorcePast.Relief) : String :=
  match p with
  | .fulfillment => "fulfillment"
  | .damagesForNonperformance => "damages"

def mergedHistoricalClaim (guards : List Guard) : Guard :=
  if guards.any (fun g => g.gaps.any (·.evidence == .disputed)) ||
      (guards.any (·.established) && guards.any (·.established false)) then
    fact priorSource "Gegenläufige Belege betreffen denselben Erfüllungs- oder Ersatzanspruch und denselben Entstehungszeitpunkt" .disputed
  else .any guards

def Termination.rules (a : Termination) (r : Review)
    (past : List PastAccrual := []) (month : Option MaintenanceMonth := none) : List (Branch String) :=
  let source := ClaimEnding.reasonSource a.cause
  let event := a.cause.occurrence.time
  let reason := match a.cause.kind with
    | .remarriage .. => "wirksame Wiederheirat"
    | .registeredPartnership .. => "Begründung der wirksamen Lebenspartnerschaft"
    | .death _ => "Tod"
  [emit "ongoing-post-divorce-maintenance-extinguished-on-the-creditors-event" r.key.portion
    ("Der laufende Unterhaltsanspruch erlischt durch " ++ reason ++ " der berechtigten Person.")
    [source] (a.byMoment r) event] ++
  ((past.filter (·.portion == r.key)).map (fun p => (p.historicalAmountAssessedAt,p.remedy))).eraseDups.map
    (fun (origin,remedy) =>
      let kind := match remedy with
        | .fulfillment => "Erfüllungsanspruch"
        | .damagesForNonperformance => "Schadensersatzanspruch wegen Nichterfüllung"
      let positions := past.filter (fun p => p.portion == r.key && p.historicalAmountAssessedAt == origin && p.remedy == remedy)
      let id := s!"accrued-past-{PastAccrual.remedyCode remedy}-{origin}-survives-the-ending"
      let target := s!"{r.key.portion} · {kind} für Zeitmarke {origin}"
      emit id target ("Der belegte frühere " ++ kind ++ " bleibt bei diesem Ereignis bestehen.")
        [priorSource,source] (mergedHistoricalClaim (positions.map (·.bound r a))) event) ++
  month.toList.map (fun m =>
    let amount := match a.dueMonthCents r m with
      | some cents => s!"Der zu diesem Zeitpunkt fällige Monatsbetrag von {cents} Cent bleibt geschuldet."
      | none => "Der bereits fällige Monatsbetrag bleibt geschuldet."
    emit "monthly-payment-already-due-survives-the-ending" m.month amount
      [monthSource,source] (a.keepsDueMonth r m) event)

end GermanLegalLean.BGB.PostDivorceEnding
