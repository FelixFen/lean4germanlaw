import GermanLegalLean.Statutes.BGB.ContinuedCommunityDescendantExclusion
import GermanLegalLean.Statutes.BGB.ContinuedCommunityAssets

namespace GermanLegalLean.Verification.IndependentContinuationDescendantExclusion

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

open ContinuedCommunityRefusal ContinuedCommunityAssets ContinuedCommunitySuccession
open InheritanceAcceptance (NominalPeriod)

private def timeFrame : CalendarLimit := ⟨381,413,.sixWeeks,.yes,.no,none,.unknown⟩
private def timeEvidence : RefusalClock :=
  ⟨contract.id,spouses.second,.known 373,.known 381,.no,.no,some 381,none,.yes,timeFrame⟩
private def refusal : RefusalReview := ⟨reviewedWithLaw,timeEvidence,.none .yes,.none .yes⟩
private def inForce : ActiveContinuation := ⟨refusal,.none .yes,"Fortgesetzte Masse V18",.yes⟩

open ContinuedCommunityExclusion ContinuedCommunityTestamentaryConsent ContinuedCommunityDescendantExclusion
open ContinuedCommunityEnding ContinuedCommunitySettlement ContinuedCommunityDistribution
open PerformanceBreach (Occurrence)
open Std.Internal (Rat mkRat)

private def testatorAct : Occurrence := ⟨"Eigener Errichtungsakt F52",331,.yes⟩
private def baseDocument := "Testament Z16"
private def will : FamilyWill :=
  ⟨spouses,contract.id,lost.estateId,"Nachlassakte K58",spouses.first,baseDocument,"Klausel Q9",testatorAct,
    .anotherTestamentaryForm "Rechtlich geprüftes wirksames Testament" baseDocument spouses.first testatorAct.name 331 .yes,.yes,.unknown⟩
private def individual : IndividualClause := ⟨will,.excludeDescendant,common.person,.yes⟩
private def notarialAct : Occurrence := ⟨"Eigenes Zustimmungshandeln V33",339,.yes⟩
private def ownConsent : ConsentInstrument :=
  ⟨.willClause individual.key,spouses.second,"Zustimmungsurkunde T80",.spousePersonally spouses.second,notarialAct,
    .notarized ⟨"Zustimmungsurkunde T80",spouses.second,notarialAct.name,339,"Zuständige Notarin","UR 23/26",.yes⟩,
    .known 343,.yes,.unknown,.yes⟩
private def realRoute : TestamentaryRoute := .individual (.documented ⟨ownConsent,.unknown,.unknown⟩)
private def twoChildReview : ContinuationReview :=
  {localReview with death.assessedAt := 700,roster.candidates := [common,otherCommon]}
private def twoCommon : ActiveContinuation :=
  {inForce with proceeding.continuation := twoChildReview, continuedPoolStillExistsAtAssessment := .no}
private def matter : TestamentaryMatter :=
  ⟨twoCommon,.noneProvedAfterCompleteReview .yes,individual,realRoute,.yes⟩
private def exclusion : ExclusionOrder := ⟨matter,common.person,.yes,.yes⟩
private def unsupportedExclusion : ExclusionOrder :=
  {exclusion with matter.route := .individual (.noneAfterExaminingThisClause .yes)}

private def actualEstate : IntestateSuccession.Context :=
  ⟨"Nur für die gesetzliche Quote ohne Fortsetzung","Bezug auf ursprüngliches Gesamtgut",spouses.first,lost.estateId,369,700,.yes,.yes,.yes⟩
private def marriedSurvivor : IntestateSuccession.Spouse :=
  ⟨spouses.second,.yes,.no,.no,.no,.no,.no,.no,.noneEstablished,.unknown⟩
private def realQuota : IntestateSuccession.Facts := {
  context := actualEstate
  family := {
    people := [namedLiving spouses.second,namedLiving common.person,namedLiving otherCommon.person]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[.line common.person .yes .yes [],.line otherCommon.person .yes .yes []],.yes⟩
  }
  spouse := some marriedSurvivor
  spouseHistoryClosed := .yes
}
private def wrongSeparation : IntestateSuccession.Facts :=
  {realQuota with spouse := some {marriedSurvivor with separationOfProperty := .yes}}
private def wrongAdjustment : IntestateSuccession.Facts :=
  {realQuota with spouse := some {marriedSurvivor with adjustmentUnder1371 := .finalSpouseShare (mkRat 1 2)}}
private def claimant : CompulsoryShareBasics.EligibleClaimant :=
  ⟨actualEstate,namedLiving common.person,.descendant 1 .yes,.no,.no,.no⟩
private def valuation : CompulsoryShareBasics.Valuation := ⟨claimant.key,369,200000,"EUR",.yes⟩
private def quota : HypotheticalShare :=
  ⟨contract.id,claimant,.fromIntestate realQuota .yes .yes,valuation,.yes,.yes,.unknown⟩
private def claim : ExclusionClaim := ⟨exclusion,"Persönlicher §1511-II-Anspruch P17",quota⟩

private def paid : ExclusionPayment :=
  ⟨"Konkret bewirkte Zahlung S77",claim.id,twoCommon.continuedPool,common.person,.known 404,.yes,.yes,.unknown,15000,.yes,none,.unknown⟩
private def excessPaid : ExclusionPayment := {paid with cents := 40000}
private def onlyPart := {excessPaid with attributablePartCents := some 15000,attributionOfThisPartVerified := .yes}
private def closing : EndContext := ⟨twoCommon,spouses.second,.known 520,.yes,.unknown⟩
private def settlement : SettlementPhase := ⟨.establishedElsewhere closing "Im Fall bestätigte Aufhebung M93" .yes,.stillUndivided .yes⟩
private def considered : Distribution := ⟨settlement,⟨600,.unknown,.unknown⟩⟩
private def assetLedger : DebtLedger := ⟨considered,[],.yes,⟨60000,.yes⟩⟩
private def surplus : Surplus := ⟨assetLedger,⟨60000,.yes⟩,.noneOwed .yes,.noneOwed .yes⟩
private def credit : CreditAtSettlement := ⟨claim,paid,surplus,.yes,.unknown,.no,.no⟩
private def benefiting : ContinuedInterest := ⟨twoCommon.continuedPool,otherCommon.person,"Verbleibender Anteil PW7",.atFirstDeath,.yes⟩
private def interior : InternalPaymentBurden := ⟨credit,benefiting,.yes,some 1,.yes⟩

theorem an_effective_exclusion_preserves_a_separately_calculated_special_amount_from_the_former_community :
    exclusion.excludesParticipation.established ∧ claim.ground.established ∧ claim.cents = some 37500 ∧
    unsupportedExclusion.excludesParticipation.established false ∧
    ({claim with calculation.onlyAttributedFormerPoolShareWithoutContinuation := .no}.cents) = none ∧
    ({claim with calculation.valuation.atDeath := 404}.cents) = none :=
  by decide

theorem only_the_payment_part_actually_bound_to_this_claim_can_be_credited_or_owed_internally :
    (paid.performed claim).established ∧
    openIssue ({paid with paidAt := .known 369}.performed claim) ∧
    ({paid with paidAt := .known 369,afterEntryWithinSameTick := .no}.performed claim).established false ∧
    ({paid with paidAt := .known 369,afterEntryWithinSameTick := .yes}.performed claim).established ∧
    hasDispute (excessPaid.postable claim) ∧ (onlyPart.postable claim).established ∧ onlyPart.postingCents = 15000 ∧
    (credit.amounts.map (·.descendantNetHalfCents)) = some 22500 ∧
    interior.amount = some 15000 ∧
    ({interior with benefitFromThisExclusion := .no}.amount) = none :=
  by decide

private def incompatibleSeparation := {claim with calculation.quota := .fromIntestate wrongSeparation .yes .yes}
private def incompatibleAdjustment := {claim with calculation.quota := .fromIntestate wrongAdjustment .yes .yes}
private def divorceSection1933 : IntestateSuccession.Facts :=
  {realQuota with spouse := some {marriedSurvivor with divorceRequirements := .yes,decedentAppliedForDivorce := .yes}}

theorem the_prior_community_survives_in_the_counterfactual_while_an_independent_spousal_exclusion_can_apply :
    incompatibleSeparation.cents = none ∧
    incompatibleAdjustment.cents = none ∧
    hasDispute (incompatibleSeparation.calculation.formerRegimePreserved twoCommon.review.death) ∧
    hasDispute (incompatibleAdjustment.calculation.formerRegimePreserved twoCommon.review.death) ∧
    ({claim with calculation.quota := .fromIntestate divorceSection1933 .yes .yes}.cents) = some 50000 :=
  by decide

theorem separately_displaced_bookkeeping_leaves_the_other_statutory_part_available :
    ({credit with anotherEffectiveAccountingAgreementDisplacesInclusion := .yes}.statutoryFor .includeInPool).established false ∧
    ({credit with anotherEffectiveAccountingAgreementDisplacesInclusion := .yes}.statutoryFor .debitDescendants).established ∧
    ({credit with anotherEffectiveAccountingAgreementDisplacesDescendantsDeduction := .yes}.statutoryFor .includeInPool).established ∧
    ({credit with anotherEffectiveAccountingAgreementDisplacesDescendantsDeduction := .yes}.statutoryFor .debitDescendants).established false ∧
    ({credit with anotherEffectiveAccountingAgreementDisplacesInclusion := .yes}.amounts.isNone) :=
  by decide

#print axioms an_effective_exclusion_preserves_a_separately_calculated_special_amount_from_the_former_community
#print axioms only_the_payment_part_actually_bound_to_this_claim_can_be_credited_or_owed_internally
#print axioms the_prior_community_survives_in_the_counterfactual_while_an_independent_spousal_exclusion_can_apply
#print axioms separately_displaced_bookkeeping_leaves_the_other_statutory_part_available

end GermanLegalLean.Verification.IndependentContinuationDescendantExclusion
