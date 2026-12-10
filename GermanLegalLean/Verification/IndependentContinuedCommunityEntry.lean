import GermanLegalLean.Statutes.BGB.ContinuedCommunityEntry

namespace GermanLegalLean.Verification.IndependentContinuedCommunityEntry

open GermanLegalLean.BGB

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityAssetAdministration CommunityLiquidation
open MarriageImpediments (Key)

set_option maxRecDepth 32000
set_option maxHeartbeats 55000000

private def spouses : Key := ⟨"Ehe X58", "Viola Stenzel", "Sven Krause"⟩
private def contract : MarriageContracts.Contract :=
  ⟨spouses,"Ehevertrag CH72",.known 80,880,.existing ⟨spouses,80,880,.yes,.yes,.no⟩,.yes,.yes⟩
private def party (who : String) : SpouseParticipation :=
  ⟨who,who,.personally,⟨some 50,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def appearance (who : String) : Appearance := ⟨who,who,"Gemeinsamer Termin K91",.known 80,.yes⟩
private def agreement : OperativeAgreement :=
  ⟨contract,⟨contract.id,"Vereinbarung einer Gütergemeinschaft",.yes,[.chooseCommunity],.yes⟩,
    .jointNotarial ⟨contract.id,"Gemeinsamer Termin K91","Notarin M57","Urkunde F24",appearance spouses.first,appearance spouses.second,.yes⟩,
    party spouses.first,party spouses.second,.noRestrictiveReferrals .yes,.known 120,.yes,.yes,.yes⟩
private def joint (atTime : Tick) : JointManagement :=
  ⟨⟨agreement,atTime,.yes⟩,.joint "Verwaltungsklausel K4" .yes⟩
private def priorCommunity : Community := (joint 335).community
open ContinuedCommunityEntry

private def lost : DeathOfSpouse := ⟨priorCommunity,426,spouses.first,spouses.second,"Nachlass N80",.known 369,.yes,.yes,.unknown⟩
private def continuation : ContinuationInstrument := .agreed agreement .yes .yes
private def common : Descendant := ⟨"Karim Stenzel",.yes,.yes,.yes⟩
private def onlyDecedent : Descendant := ⟨"Ben Stenzel",.yes,.no,.yes⟩
private def remote : Descendant := ⟨"Anja Stenzel",.yes,.yes,.unknown⟩
private def visuallyDuplicate : Descendant := {common with legallyDescendsFromSurvivor := .no}
private def otherCommon : Descendant := ⟨"Ein eigenständig belegtes gemeinsames Kind",.yes,.yes,.yes⟩
private def localRoster : DescendantRoster := ⟨[common,onlyDecedent],.individuallyChecked,.yes⟩
private def localReview : ContinuationReview := ⟨lost,continuation,localRoster⟩
private def namedLiving (id : String) : IntestateSuccession.Person := ⟨id,{atFall := .living}⟩
private def hypothetically : IntestateSuccession.Facts := {
  context := ⟨"Hypothetische Quote für dieselbe Gütergemeinschaft","Nachlass ohne die Fortsetzung",
    spouses.first,lost.estateId,369,426,.yes,.yes,.yes⟩
  family := {
    people := [namedLiving spouses.second,namedLiving common.person,namedLiving onlyDecedent.person,namedLiving remote.person]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[.line common.person .yes .yes [.line remote.person .yes .yes []],
      .line onlyDecedent.person .yes .yes []],.yes⟩
  }
  spouse := some ⟨spouses.second,.yes,.no,.no,.no,.no,.no,.no,.noneEstablished,.unknown⟩
  spouseHistoryClosed := .yes
}
private def computedRoster : DescendantRoster := ⟨[common,onlyDecedent,remote],.computed hypothetically .yes,.yes⟩
private def reviewedWithLaw : ContinuationReview := ⟨lost,continuation,computedRoster⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

theorem continued_and_ordinary_estate_treatments_have_their_own_identified_premises :
    (localReview.continued .bottom).established ∧ (localReview.ordinary .bottom).established false ∧
    (localReview.ordinary .top).established ∧ (localReview.continued .top).established false ∧
    openIssue (localReview.ordinary (.fact "Ablehnung noch nicht geprüft" .unknown)) ∧
    ({localReview with agreement := .none .yes}.ordinary .bottom).established ∧
    openIssue ({localReview with agreement := .unknown}.ordinary .bottom) ∧
    ({localReview with death.formerCommunityContinuedUntilDeath := .no}.ordinary .bottom).established false := by decide

theorem the_legal_hypothetical_share_respects_the_living_closer_descendant_and_noncommon_status :
    (reviewedWithLaw.individual common .bottom).established ∧
    (reviewedWithLaw.individual remote .bottom).established false ∧
    (reviewedWithLaw.individual onlyDecedent .bottom).established false ∧
    (reviewedWithLaw.ordinaryOutside onlyDecedent .bottom).established ∧
    reviewedWithLaw.outsideIntestateShare onlyDecedent .bottom = some (3 / 8) ∧
    reviewedWithLaw.outsideIntestateShare common .bottom = none ∧
    reviewedWithLaw.outsideIntestateShare onlyDecedent .top = none := by decide

theorem repeated_identical_data_do_not_force_the_ordinary_estate_result :
    let duplicated := {localReview with roster.candidates := [common,onlyDecedent,common]}
    (duplicated.continued .bottom).established ∧ (duplicated.ordinary .bottom).established false := by decide

theorem genuine_disputed_ancestry_is_reported_but_does_not_remove_another_confirmed_participant :
    let ambiguous := {localReview with roster.candidates := [common,visuallyDuplicate]}
    let withOther := {localReview with roster.candidates := [common,visuallyDuplicate,otherCommon]}
    openIssue (ambiguous.continued .bottom) ∧ hasDispute (ambiguous.continued .bottom) ∧
    openIssue (ambiguous.ordinary .bottom) ∧ (withOther.continued .bottom).established ∧
    (withOther.individual otherCommon .bottom).established := by decide

theorem contrary_express_legal_status_does_not_disappear_behind_the_computed_intestate_file :
    let opposed := {common with separatelyEstablishedWouldBeCalledOnIntestacy := .no}
    let r := {reviewedWithLaw with roster.candidates := [opposed,onlyDecedent,remote]}
    openIssue (r.continued .bottom) ∧ hasDispute (r.continued .bottom) := by decide

#print axioms continued_and_ordinary_estate_treatments_have_their_own_identified_premises
#print axioms the_legal_hypothetical_share_respects_the_living_closer_descendant_and_noncommon_status
#print axioms repeated_identical_data_do_not_force_the_ordinary_estate_result
#print axioms genuine_disputed_ancestry_is_reported_but_does_not_remove_another_confirmed_participant
#print axioms contrary_express_legal_status_does_not_disappear_behind_the_computed_intestate_file

theorem spouses_in_an_existing_community_can_provide_for_continuation_before_any_death :
    let proof : Branch String := mayAgreeOnFutureContinuation priorCommunity
    proof.supported ∧ proof.eventAt = some 335 ∧
    !(mayAgreeOnFutureContinuation {priorCommunity with sameCommunityContinuesAtReview := .no}).supported := by decide

#print axioms spouses_in_an_existing_community_can_provide_for_continuation_before_any_death

end GermanLegalLean.Verification.IndependentContinuedCommunityEntry
