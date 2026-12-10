import GermanLegalLean.Statutes.BGB.PartnershipContinuation

namespace GermanLegalLean.Verification.IndependentPartnershipContinuation

open GermanLegalLean GermanLegalLean.BGB PartnershipFormationAndSeat
open PartnershipManagement (Ballot BallotChoice)
open PartnershipMemberContributions (DefaultReview)
open PartnershipDissolutionGrounds PartnershipDissolutionRegister
open PartnershipQualifiedResolutions PartnershipContinuation
open PerformanceBreach (Occurrence)
open Obligations (Datum)

set_option maxRecDepth 18000
set_option maxHeartbeats 125000000

private def unresolved (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := unresolved g && g.gaps.any (·.evidence == Evidence.disputed)
private def r : Ref := ⟨"Rosenstieg-Holzbau-GbR","Gemeinsamer Handwerksvertrag W88"⟩
private def e (label : String) (atTime : Tick) : Occurrence := ⟨label,atTime,.yes⟩
private def formed : Formation := ⟨r,e "Wirksam geschlossener Gesellschaftsvertrag" 70,["Lola","Jesper","Ines"],
  "Gemeinschaftlicher Aufbau genau des Übergangshauses",350,.yes,.yes,.yes⟩
private def will : ActualWill := ⟨r,e "Gemeinsamer, aktuell geltender Außenwille" 92,.yes,.unknown,.yes,.no,.unknown⟩
private def c : Company := ⟨formed,.found (some will),.found none⟩
private def memberList : Members := ⟨r,200,formed.founders,.yes⟩
private def vote (who : String) (atTime : Tick) (choice : BallotChoice := .yes) : Ballot :=
  ⟨who,.yes,choice,.found (e ("Gültige Stimmabgabe " ++ who) atTime),.yes,.unknown⟩
private def lola := vote "Lola" 185
private def jesper := vote "Jesper" 186
private def ines := vote "Ines" 187
private def motion : Motion := ⟨⟨r,"Fortsetzung zur neuen Bauaufgabe",e "Einheitlicher Fortsetzungsbeschluss" 200,
  memberList,[lola,jesper,ines],.yes⟩,.continuation,.yes⟩
private def normalRule : DefaultReview := .noOperativeDeviation r (.chapter .section714) 200 .yes
private def expired : Dissolution := ⟨c,.externalFacts (.expiration ⟨⟨r,e "Gesellschaftsvertrag wirksam durch Befristung aufgelöst" 135,.unknown⟩,
  "Vertraglich bindende Fristenklausel W88/7",.yes⟩),.yes⟩
private def direct : Review := ⟨expired,motion,.statutory normalRule,[],
  [.byContinuationVote expired.key motion.vote.motion .yes],.yes,.yes,.unknown⟩
private def newPurposeEstablished : GroundEvidence := .purposeAchieved ⟨⟨r,e "Der frühere Zweck ist endgültig erreicht" 146,.unknown⟩,
  formed.purpose,.yes,.yes,.no⟩
private def both : Review := {direct with relevantFurtherGrounds := [⟨.externalFacts newPurposeEstablished,.yes⟩]}
private def separatePurpose : Removal := .independent newPurposeEstablished.key (e "Bindende Vereinbarung des zweifelsfrei neuen Zwecks" 177)
  (.newBusinessPurpose "Gemeinsamer Bau der Werkstatt") .yes .unknown .unknown
private def bothResolved := {both with grounds := direct.grounds ++ [separatePurpose]}
private def originalEntry : Registration := ⟨r,.society,"Registergericht des Gesellschaftssitzes","GsR 117",
  e "Wirksame Gesellschaftsregistereintragung" 107,.yes,.found 350,.yes,.yes,.unknown⟩
private def prior : PriorRegistration := .recorded originalEntry .yes .unknown

private def afterEntry : PriorRegistration := .recorded {originalEntry with entered := e "Erster Eintrag erst später" 161} .no .unknown

theorem continued_existence_and_removal_of_every_original_cause_before_the_valid_ballot_are_required :
    direct.continuedAt = some 200 ∧
    ({direct with stillExistsInLiquidationAtTheDecision := .no}.continued).established false ∧
    unresolved both.continued ∧
    bothResolved.continuedAt = some 200 ∧
    ({bothResolved with continuation.vote.ballots := [lola,jesper,{ines with choice := .no}]}.continued).established false ∧
    (direct.filingOwed prior).established ∧
    (direct.filingOwed afterEntry).established false ∧
    direct.continued.established :=
  by decide +kernel

private def samePurposeAct : Removal := .independent newPurposeEstablished.key motion.vote.adopted
  (.newBusinessPurpose "Gemeinsamer Bau der Werkstatt") .yes .unknown .yes
private def simultaneous := {bothResolved with grounds := direct.grounds ++ [samePurposeAct]}
private def anotherEarlierGround := {newPurposeEstablished.key with event := "Nicht dieser konkrete erledigte alte Zweck"}
private def unrelatedRemoval : Removal := .independent anotherEarlierGround (e "Abschluss eines anderen Zwecks" 177)
  (.newBusinessPurpose "Gemeinsamer Bau der Werkstatt") .yes .unknown .unknown
private def incorrectlyClear := {bothResolved with grounds := direct.grounds ++ [unrelatedRemoval]}

private def sameAct (effective : Evidence) : Removal := .withNewPurposeInContinuation newPurposeEstablished.key
  motion.vote.motion motion.vote.adopted.name "Gemeinsamer Bau der Werkstatt" effective
private def combined (effective : Evidence) : Review := {bothResolved with grounds := direct.grounds ++ [sameAct effective]}
private def foreignCombination : Removal := .withNewPurposeInContinuation newPurposeEstablished.key
  motion.vote.motion "Fremdes Beschlussereignis" "Gemeinsamer Bau der Werkstatt" .yes

theorem only_the_same_positively_assessed_combined_new_purpose_and_continuation_supports_that_route :
    (combined .yes).continuedAt = some 200 ∧
    unresolved (combined .unknown).continued ∧
    (combined .no).continued.established false ∧
    ({bothResolved with grounds := direct.grounds ++ [foreignCombination]}.continued).established false ∧
    disputed simultaneous.continued ∧ unresolved incorrectlyClear.continued :=
  by decide +kernel

private def opening : Opening := ⟨⟨r,e "Tatsächlich eröffnetes Insolvenzverfahren über Gesellschaftsvermögen" 139,.unknown⟩,
  "Insolvenzgericht der Gesellschaft","3 IN 27",r,.yes⟩
private def changed : Dissolution := ⟨c,.externalFacts (.opening opening),.yes⟩
private def endProceeding (id : String) : Removal := .independent changed.key (e "Juristisch wirksame Einstellung" 172)
  (.insolvencyEnded opening.court id) .yes .unknown .unknown
private def afterInsolvency := {direct with dissolution := changed, grounds := [endProceeding opening.proceeding]}

theorem only_termination_of_the_exact_proceeding_that_caused_dissolution_can_support_that_specific_path :
    afterInsolvency.continuedAt = some 200 ∧
    ({afterInsolvency with grounds := [endProceeding "4 IN 26"]}.continued).established false ∧
    unresolved ({afterInsolvency with grounds := []}.continued) :=
  by decide +kernel

#print axioms continued_existence_and_removal_of_every_original_cause_before_the_valid_ballot_are_required
#print axioms only_the_same_positively_assessed_combined_new_purpose_and_continuation_supports_that_route
#print axioms only_termination_of_the_exact_proceeding_that_caused_dissolution_can_support_that_specific_path

end GermanLegalLean.Verification.IndependentPartnershipContinuation
