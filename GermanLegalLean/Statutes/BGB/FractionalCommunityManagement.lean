import GermanLegalLean.Statutes.BGB.FractionalCommunity
import GermanLegalLean.Statutes.BGB.CaseEvidence

namespace GermanLegalLean.BGB.FractionalCommunityManagement

open FractionalCommunity
open Std.Internal (Rat mkRat)
open Obligations (Datum)
open PerformanceBreach (Occurrence)
open PaidBusinessManagement (chronology)
open SuretyAgreement (fact gap)

abbrev collectiveSource := "bgb.744.1.1.management_is_communal"
abbrev preservationSource := "bgb.744.2.1.necessary_preservation_may_be_done_individually"
abbrev priorConsentSource := "bgb.744.2.1.prior_consent_to_a_necessary_preservation_measure_may_be_demanded"
abbrev voteSource := "bgb.745.1.1.majority_can_decide_proper_administration_and_use"
abbrev weightSource := "bgb.745.1.2.majority_is_weighted_by_share"
abbrev equitableSource := "bgb.745.2.1.member_may_demand_equitable_management_when_no_regulation_exists"
abbrev substantialSource := "bgb.745.3.1.substantial_alteration_cannot_be_decided_or_demanded"
abbrev enjoymentSource := "bgb.745.3.2.proportionate_use_benefits_may_not_be_impaired_without_consent"

structure ManagementMeasure where
  community : CommunityKey
  question : String
  reviewedAt : Tick
  proposedBy : String
  characterization : String
  deriving Repr

def ManagementMeasure.scope (measure : ManagementMeasure) (community : Community) (regime : StatutoryReview)
    (source : String) : Guard :=
  if measure.community != community.key || measure.reviewedAt != community.asOf then
    gap source "Die konkrete zum Stichtag geprüfte Maßnahme im konkret gemeinschaftlichen Recht"
  else .all [regime.fractionalRegime community .management, community.membership measure.proposedBy source,
    .check "Konkrete Verwaltungs- oder Erhaltungsmaßnahme ist bezeichnet"
      (!measure.question.isEmpty && !measure.characterization.isEmpty)]

def collectiveManagement (community : Community) (regime : StatutoryReview) : Guard :=
  regime.fractionalRegime community .management

inductive PreservationExecution where
  | pending (reviewedAt : Tick) (actuallyStillAhead : Evidence)
  | carriedOut (work : Occurrence)
  | unknown | disputed
  deriving Repr

structure Preservation where
  measure : ManagementMeasure
  necessaryForKeepingTheCommonObject : Evidence := .unknown
  execution : PreservationExecution := .unknown
  deriving Repr

def Preservation.individualAuthority (record : Preservation) (community : Community) (regime : StatutoryReview) : Guard :=
  .all [record.measure.scope community regime preservationSource,
    fact preservationSource "Die bezeichnete Maßnahme ist gerade zur Erhaltung des gemeinschaftlichen Gegenstands notwendig"
      record.necessaryForKeepingTheCommonObject]

def Preservation.priorConsentClaim (record : Preservation) (community : Community) (regime : StatutoryReview) : Guard :=
  .all [record.individualAuthority community regime,
    match record.execution with
    | .pending atTime evidence =>
      if atTime == community.asOf then fact priorConsentSource "Die konkret geplante Maßnahme steht am Stichtag noch bevor" evidence
      else gap priorConsentSource "Aktueller Befund der noch nicht durchgeführten Maßnahme"
    | .carriedOut work =>
      if (work.observed community.asOf "Durchführung der bezeichneten Maßnahme" [priorConsentSource]).established then .bottom
      else gap priorConsentSource "Tatsächliche Durchführung vor oder nach dem Prüfzeitpunkt"
    | .unknown => gap priorConsentSource "Ob die konkret geplante Maßnahme noch bevorsteht"
    | .disputed => fact priorConsentSource "Durchführung der konkret geplanten Maßnahme ist streitig" .disputed]

structure BenefitImpairment where
  community : CommunityKey
  measure : String
  member : String
  evaluatedAt : Tick
  impairsTheProportionateBenefit : Evidence := .unknown
  individuallyConsentedToThisImpairment : Evidence := .unknown
  deriving Repr

private def BenefitImpairment.merge (first second : BenefitImpairment) : BenefitImpairment :=
  {first with
    impairsTheProportionateBenefit := CaseEvidence.merge first.impairsTheProportionateBenefit second.impairsTheProportionateBenefit
    individuallyConsentedToThisImpairment := CaseEvidence.merge first.individuallyConsentedToThisImpairment
      second.individuallyConsentedToThisImpairment}

structure AdministrationReview where
  measure : ManagementMeasure
  properlySuitedToTheCommonObject : Evidence := .unknown
  substantiallyChangesTheObject : Evidence := .unknown
  impairments : List BenefitImpairment
  allRelevantImpairmentsReviewed : Evidence := .unknown
  deriving Repr

def AdministrationReview.essentialChange (review : AdministrationReview) (community : Community)
    (regime : StatutoryReview) : Guard :=
  .all [review.measure.scope community regime substantialSource,
    fact substantialSource "Die konkret geplante Maßnahme verändert den gemeinschaftlichen Gegenstand wesentlich"
      review.substantiallyChangesTheObject]

def AdministrationReview.unauthorizedImpairment (review : AdministrationReview) (community : Community) : Guard :=
  let relevant := review.impairments.filter fun record =>
    record.community == community.key && record.measure == review.measure.question && record.evaluatedAt == community.asOf
  let considered := relevant.map fun first =>
    let combined := relevant.foldl (fun prior row => if row.member == first.member then prior.merge row else prior) first
    .all [community.membership first.member enjoymentSource,
      fact enjoymentSource ("Der seinem Anteil entsprechende Nutzungsumfang wird beeinträchtigt für " ++ first.member)
        combined.impairsTheProportionateBenefit,
      .deny (fact enjoymentSource "Dieselbe betroffene Person hat der konkreten Beeinträchtigung zugestimmt"
        combined.individuallyConsentedToThisImpairment)]
  .any (considered ++ [
    fact enjoymentSource "Ein weiterer noch nicht geprüfter Nutzungsanteil könnte durch die Maßnahme beeinträchtigt werden"
      (absentEvidence review.allRelevantImpairmentsReviewed)])

def AdministrationReview.noImpermissibleEffect (review : AdministrationReview) (community : Community)
    (regime : StatutoryReview) : Guard :=
  .deny (.any [review.essentialChange community regime, review.unauthorizedImpairment community])

structure Ballot where
  community : CommunityKey
  proposal : String
  voter : String
  cast : Occurrence
  isOperativeBallot : Evidence := .unknown
  supportsProposal : Evidence := .unknown
  deriving Repr

structure MajorityReview where
  administration : AdministrationReview
  ballots : List Ballot
  allOperativeBallotsRecorded : Evidence := .unknown
  deriving Repr

private def examineBallot (sameEvent : List Ballot) (asOf : Tick) : Option Evidence :=
  if !(sameEvent.any fun record => record.cast.atTime ≤ asOf) then none else
  let times := (sameEvent.filter (fun record => record.cast.established == .yes)).map (·.cast.atTime)
  let gather (field : Ballot → Evidence) :=
    sameEvent.foldl (fun state record => CaseEvidence.merge state (field record)) .unknown
  let actual := gather (·.cast.established)
  let operative := gather (·.isOperativeBallot)
  if times.eraseDups.length > 1 || actual == .disputed || operative == .disputed ||
      sameEvent.any (fun record => record.cast.name.isEmpty) then some .disputed
  else if actual == .no || operative == .no then none
  else if actual == .yes && operative == .yes then some (gather (·.supportsProposal))
  else some .unknown

private def MajorityReview.vote (review : MajorityReview) (community : Community) (member : String) : Evidence :=
  let rows := review.ballots.filter fun row => row.community == community.key && row.voter == member &&
    row.proposal == review.administration.measure.question
  let events := (rows.map (·.cast.name)).eraseDups
  let counted := events.filterMap fun name => examineBallot (rows.filter (·.cast.name == name)) community.asOf
  if counted.contains .disputed || (counted.contains .yes && counted.contains .no) then .disputed
  else if counted.contains .unknown then .unknown
  else if counted.contains .yes then .yes
  else if counted.contains .no || review.allOperativeBallotsRecorded == .yes then .no
  else if review.allOperativeBallotsRecorded == .disputed then .disputed
  else .unknown

/-- The lower bounds for assenting and non-assenting shares are independent.
    No affirmative vote is imputed to a missing ballot. -/
def MajorityReview.shareMajority (review : MajorityReview) (community : Community) (ratios : ShareReview)
    (allocationRegime : StatutoryReview) : Guard :=
  let positions := community.members.map fun member =>
    (member, ratios.apportioned community allocationRegime member, review.vote community member)
  let weighted (side : Evidence) := positions.foldl (fun total (_, proportion, vote) =>
    match proportion with
    | .found ratio => if vote == side then total + ratio else total
    | _ => total) (0 : Rat)
  let positive := weighted .yes
  let negative := weighted .no
  let bound := mkRat 1 2
  let findings (side : Evidence) := positions.filterMap fun (member, proportion, vote) =>
    match proportion with
    | .found ratio => if vote == side then
        some (fact weightSource s!"Für {member} zählt der Anteil {ratio} {if side == .yes then "zur Mehrheit" else "nicht zur Mehrheit"}" side)
      else none
    | _ => none
  if positive > bound then
    .all (findings .yes ++ [.check s!"Zustimmende Anteile von {positive} übersteigen die Hälfte aller Anteile" true])
  else if negative ≥ bound then
    .deny (.all ((findings .no).map Guard.deny ++
      [.check s!"Mindestens {negative} aller Anteile zählen nicht zur Mehrheit" true]))
  else fact weightSource "Abstimmungsbefunde und Anteilsgrößen reichen aus, um mehr als die Hälfte festzustellen"
    (if positions.any (fun (_, portion, vote) =>
      vote == .disputed || (match portion with | .disputed => true | _ => false)) then .disputed else .unknown)

def MajorityReview.authorizedDecision (review : MajorityReview) (community : Community) (regime allocationRegime : StatutoryReview)
    (ratios : ShareReview) : Guard :=
  .all [review.administration.measure.scope community regime voteSource,
    fact voteSource "Die Maßnahme entspricht Beschaffenheit, ordnungsmäßiger Verwaltung und Benutzung"
      review.administration.properlySuitedToTheCommonObject,
    review.shareMajority community ratios allocationRegime,
    review.administration.noImpermissibleEffect community regime]

structure EquitableRequest where
  administration : AdministrationReview
  existingAgreementGovernsThisQuestion : Evidence := .unknown
  existingMajorityDecisionGovernsThisQuestion : Evidence := .unknown
  bestServesAllParticipantsEquitably : Evidence := .unknown
  deriving Repr

def EquitableRequest.claim (request : EquitableRequest) (community : Community) (regime : StatutoryReview) : Guard :=
  .all [request.administration.measure.scope community regime equitableSource,
    .deny (fact equitableSource "Diese Frage ist durch eine wirksame Vereinbarung bereits geregelt"
      request.existingAgreementGovernsThisQuestion),
    .deny (fact equitableSource "Diese Frage ist durch eine wirksame Mehrheitsentscheidung bereits geregelt"
      request.existingMajorityDecisionGovernsThisQuestion),
    fact equitableSource "Die bezeichnete Regelung entspricht nach billigem Ermessen dem Interesse aller Teilhaber"
      request.bestServesAllParticipantsEquitably,
    request.administration.noImpermissibleEffect community regime]

end GermanLegalLean.BGB.FractionalCommunityManagement
