import GermanLegalLean.Statutes.BGB.PartnershipQualifiedResolutions

namespace GermanLegalLean.Verification.IndependentPartnershipQualifiedResolutions

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat
open PartnershipManagement PartnershipQualifiedResolutions
open PerformanceBreach (Occurrence)
open Obligations (Datum)

set_option maxRecDepth 16000
set_option maxHeartbeats 115000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Auenbogen-Buchrestaurierung-GbR","Wirksamer Vertrag Z39"⟩
private def e (label : String) (mark : Tick) : Occurrence := ⟨label,mark,.yes⟩
private def formation : Formation :=
  ⟨r,e "Tatsächliche Gesellschaftsgründung" 60,["Yara","Bora","Rita","Cedrik"],"Gemeinsame Buchrestaurierung",330,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Gemeinsamer Wille zum Außenbetrieb" 89,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨formation,.found (some will),.found none⟩
private def membership : Members := ⟨r,160,formation.founders,.yes⟩
private def choice (who : String) (atTime : Tick) (answer : BallotChoice) : Ballot :=
  ⟨who,.yes,answer,.found (e ("Tatsächliche Stimme " ++ who) atTime),.yes,.unknown⟩
private def yara := choice "Yara" 142 .yes
private def bora := choice "Bora" 143 .yes
private def rita := choice "Rita" 144 .yes
private def cedrik := choice "Cedrik" 145 .no
private def v : Resolution := ⟨r,"Beschluss über Auflösung der Auenbogen-GbR",e "Ermittelter Beschlusszeitpunkt" 160,
  membership,[yara,bora,rita,cedrik],.yes⟩
private def m : Motion := ⟨v,.dissolution,.yes⟩
private def byContract : MajorityClause := ⟨r,v.motion,e "Wirksam vereinbarter allgemeiner Mehrheitsentscheid" 120,
  "Allgemeine Mehrheitsklausel, nach konkreter Auslegung auch hier wirksam",.yes,.unknown,.unknown⟩
private def weight (who : String) (units : Nat) : Weight := ⟨who,"Tatsächliche Stimme " ++ who,units,.yes⟩
private def d : MajorityReview := ⟨byContract,[weight "Yara" 1,weight "Bora" 1,weight "Rita" 1,weight "Cedrik" 1],.yes,.yes,[]⟩
private def varied := {d with ballotWeights := [weight "Yara" 1,weight "Bora" 1,weight "Rita" 1,weight "Cedrik" 5]}
private def lowPro := {m with vote.ballots := [yara,bora,{rita with choice := .abstained},cedrik]}
private def completeRestraint := {m with vote.ballots := [yara,bora,rita,{cedrik with choice := .abstained}]}
private def noVote (entry : Ballot) : Ballot := {entry with
  choice := .noVote
  expressed := .found (e "Erfolgloser Termin ohne Stimmabgabe" 148)}
private def nobodyActuallyVoted := {m with vote.ballots := v.ballots.map noVote}

theorem weighted_cast_votes_must_reach_three_quarters_and_abstentions_take_no_vote_weight :
    (d.meetsStatutoryMinimum m c .dissolution).established ∧
    (d.count m c .dissolution) = ⟨3,1⟩ ∧
    (varied.count m c .dissolution) = ⟨3,5⟩ ∧
    (varied.meetsStatutoryMinimum m c .dissolution).established false ∧
    (d.count lowPro c .dissolution) = ⟨2,1⟩ ∧
    (d.meetsStatutoryMinimum lowPro c .dissolution).established false ∧
    (d.meetsStatutoryMinimum completeRestraint c .dissolution).established ∧
    (d.meetsStatutoryMinimum nobodyActuallyVoted c .dissolution).established false :=
  by decide +kernel

private def missingCedrik := {d with ballotWeights := (d.ballotWeights.filter fun chance => chance.member != "Cedrik")}

theorem a_verified_threshold_still_does_not_supply_missing_contractual_conditions_or_a_different_motion :
    (m.adopted c .dissolution (.majority d)).established ∧
    (m.adopted c .dissolution (.majority {d with meetsAnyFurtherContractualVotingRequirements := .no})).established false ∧
    (m.adopted c .continuation (.majority d)).established false ∧
    ({d with clause := {byContract with legallyBindingAndApplyingToThisSpecificResolution := .no}}.meetsStatutoryMinimum m c .dissolution).established false ∧
    unresolved (missingCedrik.meetsStatutoryMinimum m c .dissolution) :=
  by decide +kernel

private def sameIdAtDifferentTime := {d with clause := {byContract with adopted := e "Tatsächliche Stimme Yara" 120}}
private def negotiatedTooLate := {d with clause := {byContract with adopted := e "Mehrheitsklausel erst nach allen Stimmabgaben vereinbart" 154}}

private def acceptance (member : String) (cast : Tick) : VoteTiming :=
  ⟨member,"Tatsächliche Stimme " ++ member,cast,negotiatedTooLate.clause.adopted.name,
    .acceptedEarlierVote (e ("Rechtlich wirksame individuelle Übernahme " ++ member) 157) .yes .unknown .unknown⟩
private def allEarlier := [acceptance "Yara" 142,acceptance "Bora" 143,acceptance "Rita" 144,acceptance "Cedrik" 145]

theorem reused_differently_dated_vote_ids_are_disputed_and_earlier_votes_require_a_precise_later_acceptance :
    disputed (sameIdAtDifferentTime.meetsStatutoryMinimum m c .dissolution) ∧
    unresolved (negotiatedTooLate.meetsStatutoryMinimum m c .dissolution) ∧
    unresolved ({negotiatedTooLate with earlyOrSharedVotes := allEarlier.tail}.meetsStatutoryMinimum m c .dissolution) ∧
    ({negotiatedTooLate with earlyOrSharedVotes := allEarlier}.meetsStatutoryMinimum m c .dissolution).established :=
  by decide +kernel

#print axioms weighted_cast_votes_must_reach_three_quarters_and_abstentions_take_no_vote_weight
#print axioms a_verified_threshold_still_does_not_supply_missing_contractual_conditions_or_a_different_motion
#print axioms reused_differently_dated_vote_ids_are_disputed_and_earlier_votes_require_a_precise_later_acceptance

end GermanLegalLean.Verification.IndependentPartnershipQualifiedResolutions
