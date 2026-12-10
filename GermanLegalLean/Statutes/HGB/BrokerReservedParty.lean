import GermanLegalLean.Statutes.HGB.BrokerClosingNote

namespace GermanLegalLean.HGB.BrokerReservedParty

open BGB.AvoidanceGrounds (Moment Observation)

abbrev bindingSource := "hgb.95.1.1.binding-reserved-counterparty-subject-to-objections"
abbrev periodSource := "hgb.95.2.1.local-or-reasonable-nomination-period"
abbrev demandSource := "hgb.95.3.1.broker-performance-on-omission-or-objection"
abbrev exclusionSource := "hgb.95.3.2.exclusion-after-unanswered-request"

inductive Period where
  | customary (endsAt : Moment)
  | noCustom (reasonableEnd : Moment)
  | unresolved
  deriving Repr

def Period.end? : Period → Option Moment
  | .customary moment | .noCustom moment => some moment
  | .unresolved => none

structure Nomination where
  dealId : String
  designated : String
  toParty : String
  received : Observation
  justifiedObjections : Evidence
  deriving Repr

inductive Answer where
  | demands | declines | ambiguous
  deriving BEq, Repr

structure Request where
  dealId : String
  sentBy : String
  toParty : String
  received : Observation
  promptResponseEnds : Moment
  answer : Answer
  answered : Observation
  deriving Repr

structure Review where
  status : BrokerStatus.Review
  dealId : String
  acceptingParty : String
  partyToBrokeredDeal : Evidence
  noteReservesName : Evidence
  acceptedNote : Observation
  period : Period
  nomination : Nomination
  request : Option Request
  deriving Repr

def Review.scope (r : Review) : Guard := .all [
  r.status.hasBrokerStatus, .deny r.status.retailGoods,
  .check "Das vermittelte Geschäft und die annehmende Partei sind bestimmt"
    (!r.dealId.isEmpty && !r.acceptingParty.isEmpty && r.acceptingParty != r.status.assessment.subject),
  .fact "Die annehmende Person ist Partei dieses vermittelten Geschäfts" r.partyToBrokeredDeal [bindingSource],
  .fact "Die Schlußnote behält dem Makler die Bezeichnung der anderen Partei vor" r.noteReservesName [bindingSource],
  r.acceptedNote.seen r.status.assessment.asOf "Die Partei hat die Schlußnote angenommen" [bindingSource]]

def Review.nomineeDisclosed (r : Review) : Guard := .all [
  r.scope,
  .check "Die Bezeichnung für dieses Geschäft ist an die annehmende Partei gerichtet und benennt die Gegenpartei"
    (r.nomination.dealId == r.dealId && r.nomination.toParty == r.acceptingParty &&
      !r.nomination.designated.isEmpty && r.nomination.designated != r.acceptingParty),
  BrokerClosingNote.afterEvent r.acceptedNote r.nomination.received r.status.assessment.asOf bindingSource]

def Review.inTime (r : Review) : Guard := .all [
  r.nomineeDisclosed,
  match r.period.end?, r.nomination.received.when? with
  | some deadline, some named => .check "Bezeichnung bis zum Ende der ortsüblichen oder subsidiär angemessenen Frist"
      (named.noLaterThan deadline)
  | _, _ => .fact "Zugang und Ende der maßgeblichen Bezeichnungsfrist stehen fest" .unknown [periodSource]]

def Review.boundToNominee (r : Review) : Guard := .all [
  r.inTime,
  .deny (.fact "Gegen die bezeichnete Partei bestehen begründete Einwendungen" r.nomination.justifiedObjections [bindingSource])]

def Review.periodExpired (r : Review) : Guard :=
  match r.period.end? with
  | some deadline => .check "Das Ende der Bezeichnungsfrist liegt vor dem Prüfzeitpunkt"
      (!(r.status.assessment.asOf.noLaterThan deadline))
  | none => .fact "Ablauf der ortsüblichen oder angemessenen Bezeichnungsfrist" .unknown [periodSource]

def Review.groundForPerformance (r : Review) : Guard := .all [
  r.scope,
  .any [
    .all [r.periodExpired, .deny r.inTime],
    .all [r.nomineeDisclosed,
      .fact "Gegen die konkret bezeichnete Person oder Firma bestehen begründete Einwendungen"
        r.nomination.justifiedObjections [demandSource]]]]

def Review.atMoment (r : Review) (time : Moment) : Review :=
  { r with status := { r.status with assessment := { r.status.assessment with asOf := time } } }

def Request.applies (q : Request) (r : Review) : Guard := .all [
  .check "Der Makler verlangt von der anspruchsberechtigten Partei die Entscheidung zu genau diesem Geschäft"
    (q.dealId == r.dealId && q.sentBy == r.status.assessment.subject && q.toParty == r.acceptingParty),
  q.received.seen r.status.assessment.asOf "Die Partei hat die Aufforderung erhalten" [exclusionSource],
  match q.received.when? with
  | some time => .all [
    (r.atMoment time).groundForPerformance,
    .check "Der Zeitpunkt für eine noch unverzügliche Erklärung liegt ab Zugang der Aufforderung"
      (time.noLaterThan q.promptResponseEnds)]
  | none => .fact "Zeitpunkt der zugegangenen Aufforderung" .unknown [exclusionSource]]

def Request.clearPromptAnswer (q : Request) (r : Review) : Guard := .all [
  .check "Die Antwort sagt eindeutig, ob die Partei Erfüllung verlangt" (q.answer != .ambiguous),
  BrokerClosingNote.afterEvent q.received q.answered r.status.assessment.asOf exclusionSource,
  match q.answered.when? with
  | some time => .check "Die Antwort wurde nach den konkreten Umständen unverzüglich erklärt"
      (time.noLaterThan q.promptResponseEnds)
  | none => .fact "Zeitpunkt der Antwort auf die Aufforderung" .unknown [exclusionSource]]

def Review.excludedAfterRequest (r : Review) : Guard :=
  match r.request with
  | none => .bottom
  | some q => .all [
    r.groundForPerformance, q.applies r,
    .check "Die Möglichkeit zur unverzüglichen Antwort ist bereits verstrichen"
      (!(r.status.assessment.asOf.noLaterThan q.promptResponseEnds)),
    .deny (q.clearPromptAnswer r)]

def Review.maySeekBrokerPerformance (r : Review) : Guard := .all [
  r.groundForPerformance, .deny r.excludedAfterRequest,
  match r.request with
  | none => .top
  | some q => .deny (.all [
    q.applies r, q.clearPromptAnswer r, .check "Die Partei lehnt Erfüllung ausdrücklich ab" (q.answer == .declines)])]

end GermanLegalLean.HGB.BrokerReservedParty
