import GermanLegalLean.Statutes.HGB.PartnershipChallengeStanding
import GermanLegalLean.Statutes.BGB.LimitationSuspension

namespace GermanLegalLean.HGB.PartnershipChallengeDeadline

open BGB.AvoidanceGrounds (Moment Observation)
open BGB.Deadlines (Date Holidays Span StartBasis)
open BGB.LimitationSuspension (DayFact ClockResult Episode)

abbrev deadlineSource := "hgb.112.1.1.three-month-challenge-deadline"
abbrev minimumSource := "hgb.112.1.2.contractual-minimum-of-one-month"
abbrev noticeSource := "hgb.112.2.1.notice-to-entitled-partner-starts-deadline"
abbrev negotiationsSource := "hgb.112.3.1.applicable-negotiations-suspend-deadline"
abbrev floorSource := "hgb.112.3.2.exclude-negotiation-days-and-allow-at-least-one-month"

structure Notice where
  resolutionId : String
  recipient : String
  received : Observation
  legallyEffectiveAnnouncement : Evidence
  deriving Repr

structure ContractualPeriod where
  duration : Span
  agreedForThisChallenge : Evidence
  deriving Repr

structure Negotiation where
  resolutionId : String
  partner : String
  companyId : String
  concernsSubjectOrCircumstances : Evidence
  mutualNegotiation : Evidence
  beginning : Observation
  failed : Observation
  firstPausedDay : DayFact
  firstRunningAfter : DayFact
  establishedThrough : Option Date := none
  deriving Repr

structure Review where
  standing : PartnershipChallengeStanding.Review
  notice : Notice
  agreement : Option ContractualPeriod
  countingBasis : StartBasis
  negotiations : List Negotiation
  historyComplete : Evidence
  courtPlace : String
  holidays : Holidays
  effectiveFiling : Observation
  deriving Repr

def Review.resolution (r : Review) : PartnershipResolutionDefects.Resolution := r.standing.resolution

def Review.asOf (r : Review) : Moment := r.resolution.company.business.atTime

def Review.eligibleNotice (r : Review) : Guard := .all [
  r.standing.entitledToProceed,
  .check "Die Bekanntgabe betrifft diesen Beschluss und richtet sich an diese anfechtungsbefugte Person"
    (r.notice.resolutionId == r.resolution.id && r.notice.recipient == r.standing.claimant.holder),
  .fact "Eine rechtlich wirksame Bekanntgabe an diese Person ist belegt"
    r.notice.legallyEffectiveAnnouncement [noticeSource],
  r.notice.received.seen r.asOf "Der Beschluss wurde der anfechtungsbefugten Person bekanntgegeben" [noticeSource],
  match r.resolution.adopted.when?, r.notice.received.when? with
  | some adopted, some noticed =>
    .check "Die Bekanntgabe erfolgt frühestens bei der Beschlussfassung" (adopted.noLaterThan noticed)
  | _, _ => .fact "Zeitverhältnis zwischen Beschlussfassung und Bekanntgabe ist ungeklärt" .unknown [noticeSource]]

def Review.baseStart (r : Review) : Option Date := do
  if !r.eligibleNotice.established then none else
    return (← r.notice.received.when?).day

def periodLastDay (start : Date) (basis : StartBasis) (span : Span) : Option Date :=
  ((BGB.Deadlines.periodEnd start basis span).toOption).map (·.lastDay)

def ContractualPeriod.shorterThanMonth (p : ContractualPeriod) (start : Date) (basis : StartBasis) : Guard := .all [
  .fact "Der Gesellschaftsvertrag enthält diese konkrete Fristregelung" p.agreedForThisChallenge [minimumSource],
  match periodLastDay start basis p.duration, periodLastDay start basis (.months 1) with
  | some contracted, some statutory =>
    .check "Die vereinbarte Frist unterschreitet einen Kalendermonat" (compare contracted statutory == .lt)
  | none, some _ => .top
  | _, _ => .fact "Die Vergleichsgrenzen der Monatsfrist sind ungeklärt" .unknown [minimumSource]]

def Review.shortAgreementInvalid (r : Review) : Guard :=
  match r.agreement, r.baseStart with
  | none, _ => .bottom
  | some agreed, some start =>
    match r.countingBasis with
    | .unknown | .disputed =>
      let readings := (agreed.shorterThanMonth start .event, agreed.shorterThanMonth start .dayStart)
      if readings.1.established && readings.2.established then .top
      else if readings.1.established false && readings.2.established false then .bottom
      else .fact "Die Unterschreitung hängt von der ungeklärten Mitrechnung des Bekanntgabetags ab" .unknown [minimumSource]
    | basis => agreed.shorterThanMonth start basis
  | some _, none => .fact "Ohne geklärten Bekanntgabetag ist die konkrete Fristgrenze offen" .unknown [minimumSource]

def Review.unadjustedLastDay (r : Review) (start : Date) (basis : StartBasis) : Option Date :=
  match r.agreement with
  | none => periodLastDay start basis (.months 3)
  | some p =>
    match p.agreedForThisChallenge with
    | .no => periodLastDay start basis (.months 3)
    | .yes =>
      let short := p.shorterThanMonth start basis
      if short.established then periodLastDay start basis (.months 3)
      else if short.established false then periodLastDay start basis p.duration
      else none
    | .unknown | .disputed => none

def Negotiation.qualifies (n : Negotiation) (r : Review) : Guard := .all [
  r.standing.entitledToProceed,
  .check "Verhandlungspartner sind die Gesellschaft und die anfechtungsbefugte Person zu diesem Beschluss"
    (n.companyId == r.resolution.company.business.business.id &&
      n.resolutionId == r.resolution.id && n.partner == r.standing.claimant.holder),
  .fact "Die Parteien verhandeln miteinander oder durch zurechenbare Vertreter" n.mutualNegotiation [negotiationsSource],
  .fact "Die Verhandlungen betreffen den Beschlussgegenstand oder zugrunde liegende Umstände"
    n.concernsSubjectOrCircumstances [negotiationsSource],
  n.beginning.seen r.asOf "Die konkreten Verhandlungen haben bis zum Prüfzeitpunkt begonnen" [negotiationsSource],
  match r.resolution.adopted.when?, n.beginning.when? with
  | some adopted, some start =>
    .check "Die Verhandlungen zu diesem Beschluss begannen bei oder nach seiner Fassung" (adopted.noLaterThan start)
  | _, _ => .fact "Beginn der Verhandlungen im Verhältnis zur Beschlussfassung ist ungeklärt" .unknown [negotiationsSource]]

def Negotiation.episode (n : Negotiation) (r : Review) : Episode :=
  let failed : DayFact := match n.failed with
    | .occurred when => if when.noLaterThan r.asOf then .known when.day else .absent
    | .absent => .absent
    | .unknown => .unknown
    | .disputed => .disputed
  let floored := (BGB.LimitationSuspension.monthBoundary failed 1)
  let guard := .all [
    n.qualifies r,
    .fact "Der erste nicht mitzurechnende Kalendertag der Hemmung ist bestimmt" n.firstPausedDay.evidence [negotiationsSource],
    match n.beginning.when?, n.failed.when? with
    | some start, some finish => .check "Das Scheitern liegt nicht vor Verhandlungsbeginn" (start.noLaterThan finish)
    | _, _ => .top]
  let closing := match failed with
    | .known _ => n.firstRunningAfter
    | .disputed => .disputed
    | _ => .unknown
  ⟨⟨"section-112-negotiations",[negotiationsSource,floorSource],r.resolution.id,n.firstPausedDay,guard,none⟩,
    ⟨closing,n.establishedThrough,[negotiationsSource,floorSource]⟩,some floored⟩

def Review.clock (r : Review) (basis : StartBasis) : ClockResult :=
  match r.baseStart with
  | none => .openClock .baseline none
  | some start =>
    match r.unadjustedLastDay start basis with
    | none => .openClock .baseline none
    | some lastDay =>
      let first := if basis == .dayStart then start else start.addDays 1
      BGB.LimitationSuspension.computeClock
        ⟨r.resolution.id,first,lastDay.addDays 1,r.historyComplete,15000⟩
        (r.negotiations.map (·.episode r))

def Review.completedClockGuard (r : Review) (basis : StartBasis) : Guard :=
  match r.clock basis with
  | .closed .. => .top
  | .openClock .. => .fact "Klagefrist und Hemmungsgeschichte ergeben noch keine bestimmte Endgrenze" .unknown [floorSource]

def Review.qualifyingNegotiations (r : Review) : Guard :=
  .any (r.negotiations.map (·.qualifies r))

def Review.floorExtendsCountedDeadline (r : Review) : Guard :=
  match r.clock r.countingBasis with
  | .closed afterCount afterFloor =>
    .check "Die Mindestfrist nach dem Scheitern endet nach dem rechnerischen Fristende"
      (compare afterCount afterFloor == .lt)
  | .openClock .. => .fact "Verhältnis von rechnerischem Fristende und Mindestfrist ist ungeklärt" .unknown [floorSource]

def Review.noValidNoticeYet (r : Review) : Bool :=
  match r.notice.received with
  | .absent => true
  | .occurred later => !later.noLaterThan r.asOf
  | _ => false

def Review.filedInTimeOn (r : Review) (filed : Moment) (basis : StartBasis) : Guard :=
  match r.clock basis with
  | .closed _ after =>
    if compare filed.day after == .lt then .top
    else
      if r.courtPlace.isEmpty then .fact "Gerichtsort für die Berechnung des nächsten Werktags ist ungeklärt"
        .unknown [deadlineSource]
      else
        match (BGB.Deadlines.firstWorkday r.holidays r.courtPlace (after.addDays (-1)) 14).final with
        | .ok last => .check "Der wirksame Klagezeitpunkt liegt spätestens am letzten maßgeblichen Werktag"
            (compare filed.day last != .gt)
        | .error _ => .fact "Werktag oder Feiertag am Fristende ist ungeklärt" .unknown [deadlineSource]
  | .openClock (.pending _) (some examined) =>
    if compare filed.day examined == .lt then .top else r.completedClockGuard basis
  | .openClock .. =>
    match r.baseStart with
    | some start =>
      match r.unadjustedLastDay start basis with
      | some ordinary =>
        if compare filed.day ordinary != .gt then .top else r.completedClockGuard basis
      | none => r.completedClockGuard basis
    | none =>
      if r.noValidNoticeYet then .top else r.completedClockGuard basis

def Review.timely (r : Review) : Guard := .all [
  r.standing.entitledToProceed,
  r.effectiveFiling.seen r.asOf "Die Klage wurde bis zum Prüfzeitpunkt wirksam erhoben" [deadlineSource],
  match r.effectiveFiling.when?, r.resolution.adopted.when? with
  | some filed, some adopted => .all [
    .check "Die wirksame Klageerhebung liegt nicht vor dem angefochtenen Beschluss" (adopted.noLaterThan filed),
    match r.countingBasis with
    | .unknown | .disputed =>
      let dayStart := r.filedInTimeOn filed .dayStart
      let event := r.filedInTimeOn filed .event
      if dayStart.established && event.established then .top
      else if dayStart.established false && event.established false then .bottom
      else .fact "Die Fristwahrung hängt von der Mitrechnung des Bekanntgabetags oder offenen Fristtatsachen ab"
        .unknown [deadlineSource,noticeSource]
    | basis => r.filedInTimeOn filed basis]
  | _, _ => .fact "Wirksame Klageerhebung nach Beschlussfassung ist ungeklärt" .unknown [deadlineSource]]

end GermanLegalLean.HGB.PartnershipChallengeDeadline
