import GermanLegalLean.Statutes.HGB.PartnershipCompetition

namespace GermanLegalLean.HGB.PartnershipCompetitionRemedies

open BGB.AvoidanceGrounds (Moment Observation)
open BGB.Deadlines (Date Holidays Span)
open BGB.LimitationSuspension (ClockResult Episode)

abbrev damagesSource := "hgb.118.1.1.compensate-loss-from-breach"
abbrev entrySource := "hgb.118.1.2.enter-transaction-on-own-account"
abbrev handoverSource := "hgb.118.1.2.turn-over-remuneration-from-third-party-deal"
abbrev assignmentSource := "hgb.118.1.2.assign-claim-for-third-party-remuneration"
abbrev decisionSource := "hgb.118.2.1.other-partners-decide-assertion"
abbrev relativeSource := "hgb.118.3.1.three-month-knowledge-period"
abbrev absoluteSource := "hgb.118.3.2.five-year-claim-period"
abbrev otherRightsSource := "hgb.118.4.1.expulsion-and-dissolution-rights-preserved"

inductive Activity where
  | ownAccount (trade : PartnershipCompetition.Trade)
  | thirdPartyAccount (trade : PartnershipCompetition.Trade)
  | participation (stake : PartnershipCompetition.Participation)
  deriving Repr

def Activity.id : Activity → String
  | .ownAccount t | .thirdPartyAccount t => t.id
  | .participation p => p.id

def Activity.atIssue : Activity → Observation
  | .ownAccount t | .thirdPartyAccount t => t.concluded
  | .participation p => p.atIssue

def Activity.breaches (a : Activity) (s : PartnershipCompetition.Situation) : Guard :=
  match a with
  | .ownAccount t | .thirdPartyAccount t => t.prohibited s
  | .participation p => p.prohibited s

inductive Election where
  | damages | substitute | unresolved
  deriving BEq, Repr

def Election.matches (e expected : Election) (source : String) : Guard :=
  if e == .unresolved then .fact "Die Wahl der Anspruchsart ist ungeklärt" .unknown [source]
  else .check "Die Gesellschaft hat diesen Anspruch anstelle der anderen Anspruchsart gewählt" (e == expected)

structure Review where
  competition : PartnershipCompetition.Situation
  activity : Activity
  election : Election
  lossFromBreach : Evidence
  fault : Evidence
  remunerationReceived : Evidence
  remunerationOutstanding : Evidence
  deriving Repr

def Review.damages (r : Review) : Guard := .all [
  r.activity.breaches r.competition,
  r.election.matches .damages damagesSource,
  .fact "Der Gesellschaft ist durch den Wettbewerbsverstoß ein Schaden entstanden" r.lossFromBreach [damagesSource],
  .fact "Der Gesellschafter hat den Wettbewerbsverstoß zu vertreten" r.fault [damagesSource]]

def Review.entry (r : Review) : Guard :=
  match r.activity with
  | .ownAccount trade => .all [trade.prohibited r.competition,r.election.matches .substitute entrySource]
  | _ => .bottom

def Review.turnOver (r : Review) : Guard :=
  match r.activity with
  | .thirdPartyAccount trade => .all [
    trade.prohibited r.competition,
    r.election.matches .substitute handoverSource,
    .fact "Der Gesellschafter hat gerade aus diesem Fremdgeschäft Vergütung erhalten"
      r.remunerationReceived [handoverSource]]
  | _ => .bottom

def Review.assign (r : Review) : Guard :=
  match r.activity with
  | .thirdPartyAccount trade => .all [
    trade.prohibited r.competition,
    r.election.matches .substitute assignmentSource,
    .fact "Eine aus diesem Fremdgeschäft geschuldete Vergütungsforderung steht noch aus"
      r.remunerationOutstanding [assignmentSource]]
  | _ => .bottom

structure Decision where
  activityId : String
  membersAtDecision : List String
  eligiblePartners : List String
  electorateComplete : Evidence
  resolutionPassedUnderApplicableRules : Evidence
  approvedAt : Observation
  elected : Election
  deriving Repr

def Decision.supportsAssertion (d : Decision) (r : Review) : Guard :=
  let others := d.membersAtDecision.filter (· != r.competition.member.holder)
  .all [r.activity.breaches r.competition,
    .check "Beschluss und Anspruch betreffen dieselbe Zuwiderhandlung und dieselbe Anspruchsart"
      (d.activityId == r.activity.id),
    r.election.matches d.elected decisionSource,
    .fact "Der für den Beschluss maßgebliche Kreis der stimmberechtigten übrigen Gesellschafter ist vollständig ermittelt"
      d.electorateComplete [decisionSource],
    .check "Die anderen Gesellschafter und nur diese gehören zum Entscheidungskreis"
      (!others.isEmpty && d.membersAtDecision.eraseDups.length == d.membersAtDecision.length &&
        d.eligiblePartners.eraseDups.length == others.length && others.all d.eligiblePartners.contains),
    d.approvedAt.seen r.competition.asOf "Der Geltendmachungsbeschluss wurde bis zum Prüfzeitpunkt wirksam" [decisionSource],
    PartnershipChallengeProcedure.ordered r.activity.atIssue d.approvedAt decisionSource,
    .fact "Die anderen Gesellschafter haben den Beschluss nach der anwendbaren Abstimmungsregel gefasst"
      d.resolutionPassedUnderApplicableRules [decisionSource]]

structure TimeLimits where
  claimId : String
  activityId : String
  electedRemedy : Election
  claimArose : Observation
  relevantPartnersLearned : Observation
  shouldHaveLearned : Observation
  holidays : Holidays
  place : String
  historyComplete : Evidence
  episodes : List Episode
  deriving Repr

def TimeLimits.periodElapsed (t : TimeLimits) (beginning : Observation) (asOf : Moment)
    (duration : Span) (source : String) : Guard :=
  match beginning.when? with
  | none => beginning.seen asOf "Das maßgebliche fristauslösende Ereignis ist eingetreten" [source]
  | some start =>
    if !start.noLaterThan asOf then .bottom
    else
      match (BGB.Deadlines.periodEnd start.day .event duration).toOption with
      | none => .fact "Das kalendarische Fristende ist ungeklärt" .unknown [source]
      | some ordinary =>
        if compare ordinary.lastDay asOf.day != .lt then .bottom
        else
          match BGB.LimitationSuspension.computeClock
              ⟨t.claimId,start.day.addDays 1,ordinary.lastDay.addDays 1,t.historyComplete,15000⟩ t.episodes with
          | .openClock .. => .fact "Der Lauf der Verjährung ist nicht vollständig ermittelt" .unknown [source]
          | .closed _ after =>
            if compare after asOf.day == .gt then .bottom
            else
              match (BGB.Deadlines.firstWorkday t.holidays t.place (after.addDays (-1)) 14).final.toOption with
              | some last => .check "Der letzte gegebenenfalls verschobene Fristtag ist vollständig abgelaufen"
                  (compare last asOf.day == .lt)
              | none => .fact "Der letzte Werktag am maßgeblichen Ort ist ungeklärt" .unknown [source]

def TimeLimits.appliesToClaim (t : TimeLimits) (r : Review) (source : String) : Guard := .all [
  r.activity.breaches r.competition,
  .any [r.damages,r.entry,r.turnOver,r.assign],
  .check "Anspruch und Wettbewerbsverstoß sind eindeutig einander zugeordnet"
    (!t.claimId.isEmpty && t.activityId == r.activity.id),
  t.electedRemedy.matches r.election source,
  t.claimArose.seen r.competition.asOf "Der Anspruch ist bis zum Prüfzeitpunkt entstanden" [source],
  PartnershipChallengeProcedure.ordered r.activity.atIssue t.claimArose source]

def TimeLimits.knowledgePeriod (t : TimeLimits) (r : Review) (knowledge : Observation) : Guard :=
  match t.claimArose.when?, knowledge.when? with
  | some arose, some known =>
    let beginning := if arose.noLaterThan known then known else arose
    .all [PartnershipChallengeProcedure.ordered r.activity.atIssue knowledge relativeSource,
      t.periodElapsed (.occurred beginning) r.competition.asOf (.months 3) relativeSource]
  | _, _ => knowledge.seen r.competition.asOf "Der Zeitpunkt der maßgeblichen Kenntnis ist bestimmt" [relativeSource]

def TimeLimits.shortExpired (t : TimeLimits) (r : Review) : Guard := .all [
  t.appliesToClaim r relativeSource,
  .any [t.knowledgePeriod r t.relevantPartnersLearned,t.knowledgePeriod r t.shouldHaveLearned]]

def TimeLimits.longExpired (t : TimeLimits) (r : Review) : Guard := .all [
  t.appliesToClaim r absoluteSource,
  t.periodElapsed t.claimArose r.competition.asOf (.years 5) absoluteSource]

def TimeLimits.expired (t : TimeLimits) (r : Review) : Guard :=
  .any [t.shortExpired r,t.longExpired r]

structure FurtherRights where
  expulsionRequirements : Evidence
  dissolutionRequirements : Evidence
  deriving Repr

def FurtherRights.expulsionUnaffected (f : FurtherRights) (r : Review) : Guard := .all [
  r.activity.breaches r.competition,
  .fact "Die weiteren gesetzlichen Voraussetzungen einer Ausschließung sind unabhängig erfüllt"
    f.expulsionRequirements [otherRightsSource]]

def FurtherRights.dissolutionUnaffected (f : FurtherRights) (r : Review) : Guard := .all [
  r.activity.breaches r.competition,
  .fact "Die weiteren gesetzlichen Voraussetzungen der Auflösung sind unabhängig erfüllt"
    f.dissolutionRequirements [otherRightsSource]]

end GermanLegalLean.HGB.PartnershipCompetitionRemedies
