import GermanLegalLean.Statutes.BGB.CommunitySpecialDivision

namespace GermanLegalLean.Verification.IndependentCommunitySpecialDivision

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
private def pastEnd : UndividedPool := ⟨priorCommunity,.known 369,.yes,.yes,none⟩
private def settlement : SettlementContext := ⟨⟨agreement,415,.no⟩,pastEnd,.formerSpouses .yes⟩
open CommunityLiquidationAssets CommunityLiquidationBalances CommunitySpecialDivision
open CommunityTerminationEffects (JudicialTermination)
open KinshipAndParentage (Event)

private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def refundPlan : SettlementPlan := ⟨settlement,.specialRuleAfterDivorce,.noDeparture .yes⟩
private def dissolutionPlan : SettlementPlan := ⟨settlement,.calculationDateAfterJudicialTermination,.noDeparture .yes⟩
private def divorce : DivorceDecision := ⟨spouses,"Scheidungsentscheidung LK55",.known 375,.yes⟩
private def restDemand : SpouseDemand := ⟨contract.id,spouses.first,.known 383,.yes,.unknown,.unknown⟩
private def request : DivorceRestitution := ⟨refundPlan,divorce,restDemand⟩
private def initialItem : Contribution :=
  ⟨"Eingebrachte Apfelpresse B8",spouses.first,contract.id,.known 120,.ownedAtEntry .yes,
    some ⟨"Eingebrachte Apfelpresse B8",spouses.first,120,13014,.yes⟩⟩
private def giftItem : Contribution :=
  ⟨"Während der Gütergemeinschaft zugewandte Uhr",spouses.second,contract.id,.known 255,
    .privileged .gift (.known 245) .yes .no,
    some ⟨"Während der Gütergemeinschaft zugewandte Uhr",spouses.second,255,5811,.yes⟩⟩
private def eventualRight : Contribution := {
  giftItem with
  asset := "Höchstpersönliches Bezugsrecht"
  basis := .deathDependent (.extinguishedAtDeath spouses.first) .yes
  value := some ⟨"Höchstpersönliches Bezugsrecht",spouses.second,255,20,.yes⟩
}
private def postTerminationGift : Contribution := {
  giftItem with
  legalContribution := .known 395
  basis := .privileged .gift (.known 389) .yes .no
  value := some ⟨giftItem.asset,spouses.second,395,5811,.yes⟩
}
private def account : RestitutionAccount := ⟨request,[initialItem,giftItem],.yes,6000,.yes⟩
private def order : JudicialTermination :=
  ⟨priorCommunity,"Familiengericht Süd","73 F 251/26","Aufhebung A96",.known 361,.known 369,.yes,.yes,.unknown⟩
private def successfulPetition : TerminationPetition :=
  ⟨spouses.first,"Antrag T87",.known 327,order.docket,order.court,.unknown,.unknown,.unknown⟩
private def claimDate : JudicialCutoff := ⟨dissolutionPlan,⟨order,.under1469,"Antrag T87",.yes⟩,successfulPetition,restDemand⟩

theorem legal_divorce_before_partition_and_a_single_spouses_request_support_the_two_entitlements :
    request.applies.established ∧ account.measured.established ∧
    ({request with demand.preciselyThisRightInvoked := .no}.applies).established false ∧
    openIssue ({request with demand.preciselyThisRightInvoked := .unknown}.applies) ∧
    ({request with divorce.dissolvesThisMarriage := .no}.applies).established false ∧
    hasDispute ({request with divorce.becameOperative := .known 366}.applies) := by decide

theorem relevant_contribution_is_valued_at_its_legal_entry_rather_than_acquisition_or_review :
    (initialItem.valued settlement).established ∧ (giftItem.valued settlement).established ∧
    openIssue ({giftItem with value := some ⟨giftItem.asset,spouses.second,245,6421,.yes⟩}.valued settlement) ∧
    openIssue ({giftItem with value := some ⟨giftItem.asset,spouses.second,415,6421,.yes⟩}.valued settlement) ∧
    ({giftItem with basis := .privileged .gift (.known 245) .yes .yes}.counts settlement).established false ∧
    ({giftItem with basis := .privileged .gift (.known 245) .yes .yes}.excludedAsIncome settlement).established ∧
    (eventualRight.counts settlement).established ∧
    ({eventualRight with basis := .deathDependent (.arisesDueToDeath spouses.second) .yes}.valued settlement).established ∧
    ({eventualRight with basis := .deathDependent (.arisesDueToDeath "Andere Person") .yes}.counts settlement).established false := by decide

theorem private_gift_after_dissolution_does_not_count_and_death_dependent_right_has_own_boundary :
    (postTerminationGift.valued settlement).established false ∧
    openIssue ({giftItem with legalContribution := .known 369}.counts settlement) ∧
    ({eventualRight with legalContribution := .known 369}.counts settlement).established ∧
    postTerminationGift.legalContribution.time = some 395 ∧ settlement.undivided.ended.time = some 369 := by decide

theorem the_shortfall_is_charged_in_the_ratio_of_known_contributions :
    account.shortfall = 12825 ∧ account.denominator = 18825 ∧
    account.lossNumerator spouses.first = 166904550 ∧ account.lossNumerator spouses.second = 74526075 ∧
    account.refundNumerator spouses.first + account.refundNumerator spouses.second = 18825 * 6000 ∧
    openIssue ({account with contributions := [initialItem,{giftItem with value := none}]}.measured) ∧
    openIssue ({account with poolValueLegallyAvailableAndMeasured := .unknown}.measured) := by decide

theorem the_exact_successful_petition_controls_the_constructive_pendency :
    claimDate.fictionalPendency = some 327 ∧
    ({claimDate with petition.filed := .known 362}.applies).established false ∧
    ({claimDate with termination.ground := .different}.applies).established false ∧
    ({claimDate with demand.person := spouses.second}.applies).established false ∧
    openIssue ({claimDate with petition.docket := "Abweichende Akte"}.applies) ∧
    ({claimDate with petition.docket := "Aktenwechsel X",petition.attributionAfterCourtOrFileTransfer := .yes}.fictionalPendency) = some 327 ∧
    hasDispute ({claimDate with plan.context.undivided.ended := .known 368}.applies) := by decide

#print axioms legal_divorce_before_partition_and_a_single_spouses_request_support_the_two_entitlements
#print axioms relevant_contribution_is_valued_at_its_legal_entry_rather_than_acquisition_or_review
#print axioms private_gift_after_dissolution_does_not_count_and_death_dependent_right_has_own_boundary
#print axioms the_shortfall_is_charged_in_the_ratio_of_known_contributions
#print axioms the_exact_successful_petition_controls_the_constructive_pendency

end GermanLegalLean.Verification.IndependentCommunitySpecialDivision
