import GermanLegalLean.Statutes.HGB.StorageDuration
import GermanLegalLean.Statutes.BGB.LimitationSuspension

namespace GermanLegalLean.HGB.StorageLimitation

open BGB.AvoidanceGrounds (Moment Observation)
open BGB.Deadlines (Date Purpose Holidays)
open BGB.LimitationSuspension (DayFact Episode ClockResult)
open StorageInsurance (Storage reachedInOrder)
open StorageDuration (Receipt)

abbrev generalSource := "hgb.475a.1.1.transport-limitation-corresponds"
abbrev totalLossSource := "hgb.475a.1.2.total-loss-notice-start"

structure LossNotice where
  sender : String
  recipient : String
  goods : String
  received : Observation
  totalLossReported : Evidence
  deriving Repr

inductive OrdinaryStart where
  | delivered (day : DayFact)
  | deliveryDue (day : DayFact)
  | recourse (judgmentFinal performance : DayFact) (noticeWithinThreeMonths : Evidence) (fallback : DayFact)
  deriving Repr

def OrdinaryStart.day : OrdinaryStart → DayFact
  | .delivered day | .deliveryDue day => day
  | .recourse final satisfaction notice fallback =>
    match notice with
    | .yes => match final with
      | .absent => satisfaction
      | other => other
    | .no => fallback
    | .unknown => .unknown
    | .disputed => .disputed

structure Assertion where
  id : String
  claimId : String
  begins : DayFact
  noticeInTextForm : Evidence
  authorizedDeclarationByClaimant : Evidence
  rejectionInTextForm : Evidence
  resumes : DayFact
  observedUntil : Option Date
  deriving Repr

def Assertion.relevant (a : Assertion) (claimId : String) : Guard := .all [
  .check "Die Erklärung erhebt genau diesen bestimmbaren Anspruch"
    (!a.id.isEmpty && !claimId.isEmpty && a.claimId == claimId),
  .fact "Erhebung des Ersatzanspruchs ist in Textform erfolgt" a.noticeInTextForm [generalSource],
  .fact "Die Erklärung stammt von einer anspruchsberechtigten Person"
    a.authorizedDeclarationByClaimant [generalSource],
  .fact "Beginn der Hemmung ist bestimmt" a.begins.evidence [generalSource]]

def Assertion.episode (a : Assertion) (claimId : String) : Episode :=
  let endDay := match a.rejectionInTextForm with
    | .yes => a.resumes
    | .no => .absent
    | .unknown => .unknown
    | .disputed => .disputed
  ⟨⟨a.id,[generalSource],claimId,a.begins,a.relevant claimId,none⟩,
    ⟨endDay,a.observedUntil,[generalSource]⟩,none⟩

structure Variation where
  affectsLossDamageOrDelay : Evidence
  individuallyNegotiated : Evidence
  permittedUnderOtherRules : Evidence
  months : Nat
  deriving Repr

def Variation.effective (v : Variation) : Guard := .all [
  .check "Eine bestimmte positive Frist ist vereinbart" (v.months > 0),
  .fact "Andere Schranken stehen der Fristvereinbarung nicht entgegen" v.permittedUnderOtherRules [generalSource],
  .any [.deny (.fact "Die Vereinbarung betrifft einen Anspruch wegen Verlust, Beschädigung oder Verspätung"
      v.affectsLossDamageOrDelay [generalSource]),
    .fact "Die Klausel wurde im Einzelnen ausgehandelt" v.individuallyNegotiated [generalSource]]]

structure Review where
  storage : Storage
  claimId : String
  claimArisesFromStorage : Evidence
  totalLoss : Evidence
  receipt : Receipt
  lossNotice : LossNotice
  ordinary : OrdinaryStart
  qualifiedFault : Evidence
  variation : Option Variation
  compensationAgainstKeeper : Evidence
  firstRelevantAssertion : Option Assertion
  otherEpisodes : List Episode
  completeHistory : Evidence
  deadlinePurpose : Purpose
  holidays : Holidays
  deriving Repr

def Review.inScope (r : Review) : Guard := .all [
  r.storage.scope generalSource,
  .check "Der zu prüfende Anspruch ist bezeichnet" (!r.claimId.isEmpty),
  .fact "Der Anspruch beruht auf dieser Lagerung" r.claimArisesFromStorage [generalSource]]

def Review.lossNoticeStarts (r : Review) : Guard :=
  let n := r.lossNotice
  .all [r.inScope,
    .fact "Das eingelagerte Gut ist gänzlich verloren" r.totalLoss [totalLossSource],
    .check "Der Lagerhalter zeigt den Verlust dieses Lagerguts an"
      (n.sender == r.storage.assessment.subject && n.goods == r.storage.goods),
    .fact "Der Inhalt der Anzeige benennt den gänzlichen Verlust" n.totalLossReported [totalLossSource],
    match r.receipt with
    | .none => .check "Die Anzeige ist an den Einlagerer gerichtet" (n.recipient == r.storage.depositor)
    | _ => r.receipt.addressee n.recipient totalLossSource,
    n.received.seen r.storage.assessment.asOf "Verlustanzeige ist zugegangen" [totalLossSource]]

def Review.trigger (r : Review) : DayFact :=
  match r.totalLoss with
  | .yes => if r.lossNoticeStarts.established then
      r.lossNotice.received.when?.elim .unknown (fun time => .known time.day)
    else if r.lossNoticeStarts.established false then .absent else .unknown
  | .no => r.ordinary.day
  | .disputed => .disputed
  | .unknown => .unknown

def Review.periodMonths (r : Review) : BGB.Limitation.Finding Nat :=
  let standard := match r.qualifiedFault with
    | .yes => .known 36
    | .no => .known 12
    | .unknown => .unknown
    | .disputed => .disputed
  match r.variation with
  | none => standard
  | some agreed => if agreed.effective.established then .known agreed.months
    else if agreed.effective.established false then standard else .unknown

def Review.episodes (r : Review) : List Episode :=
  r.otherEpisodes ++ r.firstRelevantAssertion.toList.map fun declaration =>
    let episode := declaration.episode r.claimId
    { episode with start := { episode.start with guard := .all [episode.start.guard,
      .fact "Es handelt sich um einen Ersatzanspruch gegen den Lagerhalter"
        r.compensationAgainstKeeper [generalSource]] } }

def Review.firstDay (r : Review) (event : Date) : Date :=
  match r.totalLoss, r.ordinary with
  | .no, .recourse _ _ .yes _ => event
  | _, _ => event.addDays 1

def Review.boundary (r : Review) : DayFact :=
  match r.trigger, r.periodMonths with
  | .absent, _ => .absent
  | .disputed, _ | _, .disputed => .disputed
  | .known event, .known months =>
    let first := r.firstDay event
    let basis := if first == event then BGB.Deadlines.StartBasis.dayStart else .event
    match BGB.Deadlines.periodEnd event basis (.months months) with
    | .error _ => .unknown
    | .ok raw =>
      let endDate := if r.completeHistory == .yes && r.episodes.isEmpty then some raw.lastDay else
        match BGB.LimitationSuspension.computeClock
          ⟨r.claimId,first,raw.lastDay.addDays 1,r.completeHistory,1500⟩ r.episodes with
        | .closed _ adjusted => some (adjusted.subDays 1)
        | .openClock .. => none
      match endDate with
      | none => .unknown
      | some lastDay =>
        let date := { raw with lastDay := lastDay }
        (BGB.Deadlines.adjustEnd .period date r.deadlinePurpose r.holidays 14).exclusiveBoundary.elim
          .unknown BGB.Limitation.Finding.known
  | _, _ => .unknown

def Review.expired (r : Review) : Guard := .all [
  r.inScope,
  match r.boundary with
  | .known day => .check "Die erste Tagesgrenze nach Ablauf der Verjährungsfrist ist erreicht"
      (compare r.storage.assessment.asOf.day day != .lt)
  | .absent => .bottom
  | .unknown => .fact "Fristbeginn, Dauer oder Ende sind nicht ermittelt" .unknown [generalSource]
  | .disputed => .fact "Verjährungsdaten sind widersprüchlich" .disputed [generalSource]]

end GermanLegalLean.HGB.StorageLimitation
