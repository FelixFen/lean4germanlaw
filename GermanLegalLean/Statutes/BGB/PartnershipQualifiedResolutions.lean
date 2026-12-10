import GermanLegalLean.Statutes.BGB.PartnershipDissolutionGrounds
import GermanLegalLean.Statutes.BGB.PartnershipManagement

namespace GermanLegalLean.BGB.PartnershipQualifiedResolutions

open PartnershipFormationAndSeat (Company Ref followsOrSameEvent)
open PartnershipManagement (Resolution Ballot)
open PartnershipMemberContributions (DefaultReview)
open PartnershipDissolutionGrounds (CompanyEvent EstablishedGround)
open PaidBusinessManagement (chronology fact gap ordered)
open PerformanceBreach (Occurrence)
open Obligations (Datum)

abbrev dissolutionSource := "bgb.732.0.1.three-quarters-of-the-votes-cast-to-dissolve"
abbrev continuanceVoteSource := "bgb.734.2.1.three-quarters-of-the-votes-cast-to-continue"

inductive Subject where
  | dissolution | continuation
  deriving BEq, Repr

def Subject.source : Subject → String
  | .dissolution => dissolutionSource
  | .continuation => continuanceVoteSource

structure Motion where
  vote : Resolution
  subject : Subject
  actuallyConcernsThisSpecificLegalResult : Evidence := .unknown
  deriving Repr

def Motion.bound (m : Motion) (c : Company) (which : Subject) : Guard := .all [
  c.canHoldRightsAndDebts m.vote.adopted.atTime,
  m.vote.bound c which.source,
  .check "Der konkrete Beschluss ist auf genau den hier geprüften Rechtsgegenstand gerichtet" (m.subject == which),
  fact which.source "Die Auslegung des konkreten Beschlusses ergibt diesen Gegenstand" m.actuallyConcernsThisSpecificLegalResult]

structure MajorityClause where
  company : Ref
  motion : String
  adopted : Occurrence
  activeClause : String
  legallyBindingAndApplyingToThisSpecificResolution : Evidence := .unknown
  afterInceptionAtSameTime : Evidence := .unknown
  appliesBeforeVoteAtSameTime : Evidence := .unknown
  deriving Repr

def MajorityClause.applies (k : MajorityClause) (m : Motion) (c : Company) (which : Subject) : Guard :=
  let s := which.source
  .all [
    .check "Der zugeordnete Gesellschaftsvertrag sieht für diesen bestimmten Beschluss die Mehrheitsentscheidung vor"
      (k.company == m.vote.ref && k.company == c.formation.ref && k.motion == m.vote.motion && !k.activeClause.isEmpty && !k.adopted.name.isEmpty),
    k.adopted.observed c.formation.asOf "Konkrete gesellschaftsvertragliche Mehrheitsabrede" [s],
    chronology s [c.formation.founded,k.adopted,m.vote.adopted],
    followsOrSameEvent s "Die Abrede ist Bestandteil dieser wirksamen Gesellschaftsvereinbarung"
      c.formation.founded k.adopted k.afterInceptionAtSameTime,
    ordered s "Die Mehrheitsabrede ist spätestens bei Abgabe der Stimmen und Beschlussfassung anwendbar"
      k.adopted m.vote.adopted k.appliesBeforeVoteAtSameTime,
    fact s "Die tatsächlich wirksame Mehrheitsabrede gilt für genau diesen Beschluss"
      k.legallyBindingAndApplyingToThisSpecificResolution]

structure Weight where
  member : String
  actualVote : String
  units : Nat
  sameNormalizedUnitAsOtherValidVotes : Evidence := .unknown
  deriving Repr

structure CastVotes where
  yes : Nat := 0
  no : Nat := 0
  deriving BEq, DecidableEq, Repr

def CastVotes.total (r : CastVotes) : Nat := r.yes + r.no

def CastVotes.minimum (r : CastVotes) : Bool := decide (0 < r.total ∧ 3 * r.total ≤ 4 * r.yes)

theorem CastVotes.minimum_iff (r : CastVotes) : r.minimum = true ↔ 0 < r.total ∧ 3 * r.total ≤ 4 * r.yes := by
  simp [CastVotes.minimum]

structure CheckedVote where
  proof : Guard
  weight : CastVotes := {}
  deriving Repr

inductive VoteTimingRoute where
  | sharedTime (applicableClauseAlreadyOperativeAtTheVote : Evidence)
  | acceptedEarlierVote (acceptance : Occurrence) (legalAcceptanceOfThisExactEarlierVoteUnderThisClause : Evidence)
      (afterClauseAtSharedTime : Evidence) (effectiveAtDecisionAtSharedTime : Evidence)
  deriving Repr

structure VoteTiming where
  member : String
  originalVote : String
  castAt : Tick
  clauseEvent : String
  route : VoteTimingRoute
  deriving Repr

structure MajorityReview where
  clause : MajorityClause
  ballotWeights : List Weight
  legallyCompleteClassificationOfAllVotesForThisMotion : Evidence := .unknown
  meetsAnyFurtherContractualVotingRequirements : Evidence := .unknown
  earlyOrSharedVotes : List VoteTiming := []
  deriving Repr

private def Ballot.observe (b : Ballot) (m : Motion) (c : Company) (s : String) (answer : Occurrence → Guard) : Guard :=
  b.expressed.checked "Individuelle tatsächliche Stimmabgabe zu diesem Beschluss" [s] fun occurrence => .all [
    .check "Konkreter Abstimmungsvorgang ist identifiziert" !occurrence.name.isEmpty,
    occurrence.observed c.formation.asOf "Tatsächliche Stimme zum konkreten Beschluss" [s],
    chronology s [c.formation.founded,m.vote.adopted,occurrence],
    followsOrSameEvent s "Die Stimme gehört zur konkreten Beschlussfassung"
      occurrence m.vote.adopted b.countedAtDecisionSharedMarker,
    answer occurrence]

def MajorityReview.voteGoverned (d : MajorityReview) (m : Motion) (c : Company) (s : String)
    (member : String) (cast : Occurrence) : Guard :=
  let clause := d.clause.adopted
  if clause.name == cast.name then
    fact s "Mehrheitsabrede und konkret berücksichtigte Stimme tragen dieselbe Ereigniskennung" .disputed
  else if clause.atTime < cast.atTime then .top
  else
    match d.earlyOrSharedVotes.filter (fun v => v.member == member && v.originalVote == cast.name &&
          v.castAt == cast.atTime && v.clauseEvent == clause.name) with
    | [] => gap s "Die frühe Stimme oder gemeinsame Zeitmarke braucht einen konkret zugeordneten rechtlichen Zählbeleg"
    | [review] => match review.route with
      | .sharedTime already => .all [
        .check "Besondere Reihenfolge bezieht sich auf tatsächlich gleiche Zeitmarken" (clause.atTime == cast.atTime),
        fact s "Die wirksame Mehrheitsabrede galt bei dieser konkreten Stimmabgabe bereits" already]
      | .acceptedEarlierVote acceptance legallyAccepted afterClauseShared beforeDecisionShared => .all [
        .check "Rechtliche Übernahme ist ein bestimmter, gesonderter Vorgang für eine frühere abgegebene Stimme"
          (!acceptance.name.isEmpty && cast.atTime < clause.atTime),
        acceptance.observed c.formation.asOf "Konkrete rechtlich geprüfte Übernahme der früheren Stimme" [s],
        chronology s [clause,cast,acceptance,m.vote.adopted],
        ordered s "Diese Übernahme der früheren Stimme folgt der wirksamen Mehrheitsabrede" clause acceptance afterClauseShared,
        followsOrSameEvent s "Die rechtlich wirksame Übernahme erfolgt vor oder bei diesem Beschluss" acceptance
          m.vote.adopted beforeDecisionShared,
        fact s "Die konkret bezeichnete frühere Stimme ist rechtlich wirksam in die Beschlussfassung unter dieser Mehrheitsabrede übernommen"
          legallyAccepted]
    | _ => fact s "Mehrere zeitliche Zählbelege für dieselbe konkret abgegebene Stimme" .disputed

private def MajorityReview.castVote (d : MajorityReview) (b : Ballot) (m : Motion) (c : Company) (s : String) : CheckedVote :=
  let actual := b.expressed.value?
  let validWeight := d.ballotWeights.filter fun w => w.member == b.member && actual.any (fun evt => w.actualVote == evt.name)
  match validWeight with
  | [w] =>
    let assent := b.choice == .yes
    ⟨Ballot.observe b m c s fun occurrence => .all [
      d.voteGoverned m c s b.member occurrence,
      .check "Stimmgewicht ist genau der abgegebenen Stimme dieser Person zugeordnet und positiv" (w.actualVote == occurrence.name && 0 < w.units),
      fact s "Das einheitlich normierte Gewicht beruht auf der für diese konkrete Stimme geltenden rechtlichen Zählweise"
        w.sameNormalizedUnitAsOtherValidVotes], if assent then ⟨w.units,0⟩ else ⟨0,w.units⟩⟩
  | [] => ⟨gap s "Das normierte Stimmgewicht genau dieser abgegebenen Stimme ist offen",{}⟩
  | _ => ⟨fact s "Für dieselbe abgegebene Stimme werden mehrere Gewichtungen angegeben" .disputed,{}⟩

private def MajorityReview.memberVote (d : MajorityReview) (m : Motion) (c : Company) (s who : String) : CheckedVote :=
  match m.vote.ballots.filter (·.member == who) with
  | [] => ⟨gap s "Tatsächliche Stimme oder rechtlicher Ausschluss dieser konkreten Person ist noch nicht festgestellt",{}⟩
  | [b] =>
    match b.eligibleInThisDecision,b.choice,b.legallyEffectiveForThisMotion with
    | .disputed,_,_ | _,.disputed,_ | _,_,.disputed => ⟨fact s "Stimmberechtigung oder Stimme in diesem konkreten Beschluss ist streitig" .disputed,{}⟩
    | .no,.yes,.yes | .no,.no,.yes => ⟨fact s "Dieselbe Stimme ist wirksam und die Person zugleich vom Stimmrecht ausgeschlossen" .disputed,{}⟩
    | .no,_,_ => ⟨fact s "Für diese Person ist konkret keine stimmberechtigte Stimme abzugeben" .yes,{}⟩
    | .yes,.noVote,_ => ⟨fact s "Die vollständige Akte führt für diese Person ausdrücklich keine abgegebene Stimme" .yes,{}⟩
    | .yes,.abstained,_ => ⟨Ballot.observe b m c s fun _ => fact s "Die konkret dokumentierte Enthaltung zählt bei diesem Beschluss nicht zu den abgegebenen Ja- und Nein-Stimmen" .yes,{}⟩
    | .yes,.yes,.yes | .yes,.no,.yes => d.castVote b m c s
    | .yes,.yes,.no | .yes,.no,.no => ⟨Ballot.observe b m c s fun _ => fact s "Der rechtlich geprüfte unwirksame Abgabevorgang zählt bei diesem Beschluss nicht" .yes,{}⟩
    | _,_,_ => ⟨gap s "Für die konkrete Person sind Stimmberechtigung, tatsächliche Stimme oder ihre rechtliche Zählbarkeit offen",{}⟩
  | _ => ⟨fact s "Mehrere nicht eindeutig zugeordnete Stimmakten derselben Person zum selben Antrag" .disputed,{}⟩

def MajorityReview.decisions (d : MajorityReview) (m : Motion) (c : Company) (which : Subject) : List CheckedVote :=
  m.vote.membership.people.map (d.memberVote m c which.source)

def MajorityReview.countVerified (d : MajorityReview) (m : Motion) (c : Company) (which : Subject) : Guard :=
  let s := which.source
  .all [m.bound c which,d.clause.applies m c which,
    fact s "Vollständige rechtliche Einordnung aller Personen, Stimmen, Enthaltungen und Gewichte zum konkreten Gegenstand"
      d.legallyCompleteClassificationOfAllVotesForThisMotion,
    .all ((d.decisions m c which).map (·.proof))]

def MajorityReview.count (d : MajorityReview) (m : Motion) (c : Company) (which : Subject) : CastVotes :=
  (d.decisions m c which).foldl (fun result checked => ⟨result.yes + checked.weight.yes,result.no + checked.weight.no⟩) {}

def MajorityReview.meetsStatutoryMinimum (d : MajorityReview) (m : Motion) (c : Company) (which : Subject) : Guard :=
  let all := d.countVerified m c which
  if !all.established then all else
    let proven := d.count m c which
    .all [all,.check s!"Mindestens drei Viertel der gültig abgegebenen Stimmen sind Ja-Stimmen ({proven.yes} von {proven.total})"
      proven.minimum]

inductive Regime where
  | statutory (review : DefaultReview)
  | majority (review : MajorityReview)
  | unresolved | disputed
  deriving Repr

def Motion.adopted (m : Motion) (c : Company) (which : Subject) (regime : Regime) : Guard := .all [
  m.bound c which,
  match regime with
  | .statutory review => m.vote.unanimouslyAdopted c review
  | .majority review => .all [review.meetsStatutoryMinimum m c which,
      fact which.source "Auch zusätzlich zu dieser gesetzlichen Untergrenze geltende konkrete vertragliche Abstimmungsvoraussetzungen sind erfüllt"
        review.meetsAnyFurtherContractualVotingRequirements]
  | .unresolved => gap which.source "Prüfung des für die konkrete Beschlussfassung einschlägigen Stimmregimes"
  | .disputed => fact which.source "Für den konkreten Beschluss gelten laut Akte gleichzeitig unterschiedliche Stimmregeln" .disputed]

def Motion.dissolutionGround (m : Motion) (c : Company) (regime : Regime) : EstablishedGround :=
  let event : CompanyEvent := ⟨m.vote.ref,m.vote.adopted,.unknown⟩
  let d : PartnershipDissolutionGrounds.Resolution := ⟨event,m.vote.motion,.yes⟩
  ⟨event.key .resolution,.all [m.adopted c .dissolution regime,d.effective c]⟩

end GermanLegalLean.BGB.PartnershipQualifiedResolutions
