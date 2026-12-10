import GermanLegalLean.Statutes.BGB.ContinuedCommunityShareOrders
import GermanLegalLean.Statutes.BGB.ContinuedCommunityAssets

namespace GermanLegalLean.Verification.IndependentContinuationShareOrders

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


open ContinuedCommunityShareOrders

private def liveShare : ContinuedInterest := ⟨twoCommon.continuedPool,common.person,"Konkreter Anteilsbestand O18",.atFirstDeath,.yes⟩
private def preparedMatter (kind : WillKind) (subject marker : String) : TestamentaryMatter :=
  let specialWill := {will with clause := marker}
  let specialClause := IndividualClause.mk specialWill kind subject .yes
  let personalConsent := {ownConsent with target := .willClause specialClause.key}
  {matter with clause := specialClause, route := .individual (.documented ⟨personalConsent,.unknown,.unknown⟩)}
private def reduceMatter := preparedMatter .reduceShare liveShare.share "Klausel zur Kürzung M88"
private def reductionTarget : ShareTarget := ⟨reduceMatter,liveShare,considered,.yes⟩
private def initialShare : OriginalShareValue :=
  .assessed ⟨twoCommon.continuedPool,liveShare.share,liveShare.person,considered.point.atTime,8000,.yes⟩
private def reduced : Reduction := ⟨reductionTarget,initialShare,.fixedCents 5600⟩
private def recipientA := "Flora Schmitz"
private def recipientB := "Heinrich Krauß"
private def giftA : GiftFromRemovedShare :=
  ⟨preparedMatter .transferDeprivedAmount recipientA "Zuwendung an Flora",.reduction reduced,reduceMatter.clause.key,recipientA,.yes,2000,.yes⟩
private def giftB : GiftFromRemovedShare :=
  ⟨preparedMatter .transferDeprivedAmount recipientB "Zuwendung an Heinrich",.reduction reduced,reduceMatter.clause.key,recipientB,.yes,2000,.yes⟩

theorem the_half_floor_independently_limits_the_removed_and_then_assigned_amount :
    (reduced.applies).established ∧
    reduced.retainedCents = some 5600 ∧ reduced.removedCents = some 2400 ∧
    ({reduced with retained := .fixedCents 4000}.applies).established ∧
    ({reduced with retained := .fixedCents 3999}.applies).established false ∧
    ({reduced with retained := .fraction (mkRat 1 2),original := .unknown}.applies).established ∧
    ({reduced with retained := .fraction (mkRat 1 2),original := .unknown}.retainedCents) = none ∧
    (giftA.applies).established ∧ ({giftA with actualAssignedCents := 2401}.applies).established false :=
  by decide

private def overBudget : GiftLedger := ⟨.reduction reduced,[giftA,giftB],.yes⟩
private def claimA := {giftA with actualAssignedCents := 1000}
private def claimB := {giftB with actualAssignedCents := 1400}
private def fitLedger : GiftLedger := ⟨.reduction reduced,[claimA,claimB,claimA],.yes⟩

theorem the_same_removed_amount_cannot_fund_two_assignments_above_its_legal_total :
    giftA.sourceClause == giftB.sourceClause ∧
    (giftA.applies).established ∧ (giftB.applies).established ∧ reduced.removedCents = some 2400 ∧
    overBudget.totalClaims = 4000 ∧ hasDispute overBudget.covered ∧
    openIssue (overBudget.allocationFor giftA) ∧ openIssue (overBudget.allocationFor giftB) ∧
    fitLedger.totalClaims = 2400 ∧ (fitLedger.allocationFor claimA).established ∧
    (fitLedger.allocationFor claimB).established :=
  by decide

private def protectionMatter := preparedMatter .restrictShare liveShare.share "Klausel zum Schutz dieses Anteils S26"
private def protectionTarget : ShareTarget := ⟨protectionMatter,liveShare,considered,.yes⟩
private def openingEvent : Occurrence := ⟨"Erster tatsächlicher Todesfall A37",369,.yes⟩
private def claimantContext : CompulsoryShareDeprivation.Matter :=
  ⟨{claimant with estate.id := protectionMatter.clause.will.probateCase},openingEvent⟩
private def protectionWill : CompulsoryShareDeprivation.Disposition :=
  ⟨claimantContext.scope,spouses.first,will.document,protectionMatter.clause.will.clause,liveShare.share,will.execution,will.form,.no⟩
private def protectionClause := CompulsoryShareProtection.clauseKey protectionWill
private def relevantRisk : CompulsoryShareProtection.Risk :=
  ⟨protectionClause,"Rechtlich geprüfte aktuelle Überschuldung K9",.overIndebtedness,.yes,.yes,.yes⟩
private def atOpening : CompulsoryShareProtection.OpeningReview :=
  ⟨protectionClause,relevantRisk.cause,openingEvent,.specificOverIndebtednessCeased .no⟩
private def transfer : CompulsoryShareProtection.TransferPlan :=
  ⟨protectionClause,.propertyLeftToTheDescendant liveShare.share .yes,.subsequentHeirs,.yes,.yes⟩
private def protectiveCase : CompulsoryShareProtection.Review := ⟨claimantContext,protectionWill,relevantRisk,atOpening,some transfer,none,none⟩
private def protection : Protection := ⟨protectionTarget,protectiveCase,.yes,.uponEntry .yes⟩

private def successorA := "Verena Stenzel"
private def successorB := "Emil Stenzel"
private def successorFacts : IntestateSuccession.Facts := {
  context := ⟨"Eigener späterer Erbfall des geschützten Abkömmlings", "Spätere Berufungsprüfung",common.person,"Nachlass des Abkömmlings",550,700,.yes,.yes,.yes⟩
  family := {
    people := [namedLiving successorA,namedLiving successorB]
    legalRelationshipsReviewed := .yes
    descendants := ⟨[.line successorA .yes .yes [],.line successorB .yes .yes []],.yes⟩
  }
  spouseHistoryClosed := .yes
}
private def secondDeath : CompulsoryShareProtection.SuccessorMatter :=
  ⟨protectionClause,liveShare.share,⟨"Tatsächlicher späterer Todesfall des Geschützten",550,.yes⟩,successorFacts,.yes⟩

private def historicButNoLongerHeld : Protection :=
  {protection with target.interest.heldThisShareAtTime := .no}
private def laterParticipation : Protection :=
  {protection with historicalParticipation := .uponLaterLegallyBoundEvent (.known 540) .yes .yes .unknown}
private def priorToLaterParticipation : CompulsoryShareProtection.SuccessorMatter :=
  {secondDeath with laterDeath.atTime := 530, statutorySuccession.context.fallAt := 530}

theorem the_historical_protective_successorship_survives_the_participants_later_death :
    (protection.ground).established ∧ (protection.transferApplies).established ∧
    ((protection.successors secondDeath).map IntestateSuccession.shareSum) = some 1 ∧
    (historicButNoLongerHeld.transferApplies).established ∧
    ((historicButNoLongerHeld.successors secondDeath).map IntestateSuccession.shareSum) = some 1 ∧
    openIssue ({protection with historicalParticipation := .unknown}.transferApplies) ∧
    ((laterParticipation.successors secondDeath).map IntestateSuccession.shareSum) = some 1 ∧
    (laterParticipation.successors priorToLaterParticipation) = none ∧
    ({protection with file.opening.circumstances := .specificOverIndebtednessCeased .yes}.ground).established false :=
  by decide

#print axioms the_half_floor_independently_limits_the_removed_and_then_assigned_amount
#print axioms the_same_removed_amount_cannot_fund_two_assignments_above_its_legal_total
#print axioms the_historical_protective_successorship_survives_the_participants_later_death

end GermanLegalLean.Verification.IndependentContinuationShareOrders
