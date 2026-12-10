import GermanLegalLean.Statutes.BGB.CommunitySettlementMaturity

namespace GermanLegalLean.BGB.IndependentSettlementMaturity

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunitySoleManagement
open CommunityPropertyOffsets CommunitySettlementMaturity
open MarriageImpediments (Key)

set_option maxRecDepth 26000
set_option maxHeartbeats 30000000

private def couple : Key := ⟨"Ehe A51", "Amina Kruse", "Jens Schmidt"⟩
private def contract (id : String) (signed : Tick) : MarriageContracts.Contract :=
  ⟨couple, id, .known signed, 750, .existing ⟨couple, signed, 750, .yes, .yes, .no⟩, .yes, .yes⟩
private def attendance (side : String) (date : Tick) : Appearance := ⟨side, side, "Termin A33", .known date, .yes⟩
private def declaration (side : String) : SpouseParticipation :=
  ⟨side,side,.personally,⟨some 45,.no,.no,.no,.no,.no⟩,.noneApplicable .yes⟩
private def agreement (id : String) (start : Tick) (change : Change := .chooseCommunity) : OperativeAgreement :=
  ⟨contract id start, ⟨id,"Vollständig erfasste ehevertragliche Abrede",.yes,[change],.yes⟩,
    .jointNotarial ⟨id,"Termin A33","Notarin Sander","Urkunde zum Vertrag " ++ id,
      attendance couple.first start,attendance couple.second start,.yes⟩,
    declaration couple.first,declaration couple.second,.noRestrictiveReferrals .yes,.known start,.yes,.yes,.yes⟩
private def firstAgreement := agreement "Erste Gütergemeinschaft" 165
private def firstCommunity : Community := ⟨firstAgreement, 260, .yes⟩
private def generalReview : Community := {firstCommunity with reviewedAt := 660}
private def item : Classification := ⟨generalReview,
  ⟨couple,firstAgreement.contract.id,"Acker F32",couple.first,"Eigentum des Gesamtguts am Acker",.initial .yes,.yes,.yes,.yes⟩,
  [],.yes⟩
private def manager : SoleManagement :=
  ⟨generalReview,.sole couple.first "Verwaltungsklausel Q7" .yes,couple.first,couple.second⟩
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def supported (rows : List (Branch String)) (id : String) : Bool := rows.any (fun r => r.id == id && r.supported)
private def child := "Kind Emmi Kruse"
private def endowment : EndowmentReview := ⟨manager,"Aussteuer Q79",child,.promise,.known 660,
  .ofOne couple.second .yes,10000,.yes,.yes,.yes,⟨6000,.yes⟩,
  .consent "Zugestimmter Teil" couple.second "Aussteuer Q79" (.known 650) 7000 .yes,705⟩
private def privateAsset : Classification := ⟨{generalReview with reviewedAt := 635},
  ⟨couple,firstAgreement.contract.id,"Zugewiesenes persönliches Nießbrauchsrecht T6",couple.first,"Eigener nicht übertragbarer Titel",.initial .yes,.yes,.no,.yes⟩,
  [],.yes⟩
private def propertyUse : AssetUse :=
  ⟨manager,"Verwendung von Ausstattungsmaterial C67",privateAsset,.poolForOwnPrivate,.known 660,3700,.yes,.yes,.yes,.yes⟩
private def debt : PaymentClaim := ⟨manager,"Außen unabhängig beurteilte interne Restschuld P32",.toPool couple.second,.known 660,10000,.yes⟩
private def liquid : PrivateLiquidity := ⟨couple.second,debt.debt,705,⟨5000,.yes⟩,⟨2500,.yes⟩,.yes⟩
private def review : MaturityReview := ⟨debt,705,.stillInForce .yes,some liquid,.yes⟩

theorem a_legal_endowment_uses_affirmed_parentage_and_measured_amounts_for_distinct_grounds :
    let common : EndowmentReview := {endowment with childOf := .common .yes,kind := .actualProvision}
    let hesitant : EndowmentReview := {endowment with consent := .unknown}
    let fullyAppropriate : EndowmentReview := {hesitant with measure.cents := 10000}
    let noConsent : EndowmentReview := {endowment with consent := .noneEstablished .yes}
    let wrongConsent : EndowmentReview := {endowment with
      consent := .consent "Nicht diese Ausstattung" couple.second "Fremder Vorgang" (.known 650) 10000 .yes}
    let managerParent : EndowmentReview := {endowment with childOf := .ofOne couple.first .yes}
    common.common.established ∧ common.commonExcess = 4000 ∧
    endowment.otherParentsShare = some 7000 ∧
    noConsent.otherParentsShare = some 6000 ∧
    hesitant.otherParentsShare = none ∧
    supported hesitant.rules "nichtverwaltender-elternteil-traegt-angemessenen-umfang" ∧
    fullyAppropriate.otherParentsShare = some 10000 ∧
    wrongConsent.otherParentsShare = none ∧
    supported managerParent.rules "alleiniger-elternteil-als-verwalter-traegt-ausstattung" ∧
    ({endowment with assessedAsEndowment := .no}.otherParent couple.second).established false := by decide

theorem actual_use_of_the_appropriately_identified_private_value_has_two_directions :
    let towardPool : AssetUse := {propertyUse with direction := .ownPrivateForPool}
    let foreign : AssetUse := {towardPool with privateAsset.asset.spouse := couple.second}
    propertyUse.applies.established ∧ towardPool.applies.established ∧
    propertyUse.rule.id = "verwalter-ersetzt-wert-zum-gesamtgut" ∧
    towardPool.rule.id = "verwalter-hat-ersatzanspruch-aus-dem-gesamtgut" ∧
    foreign.applies.established false ∧
    {towardPool with actualApplicationOfAssets := .no}.applies.established false ∧
    openGuard {towardPool with privateClassificationRelevantForThisUse := .unknown}.applies ∧
    {towardPool with valueCents := 0}.applies.established false := by decide

theorem partial_payment_rest_assessment_and_identification_are_independent_of_actual_payment :
    let missing : MaturityReview := {review with available := some {liquid with special.establishedAvailable := .unknown}}
    let fullEarly : MaturityReview := {review with available := some {liquid with reserved.cents := 12000,special.establishedAvailable := .unknown}}
    let otherDebt : MaturityReview := {review with available := some {liquid with obligation := "Andere Forderung"}}
    let after : MaturityReview := {review with closing := .ended firstAgreement.contract.id (.known 698) .yes .unknown}
    let beforeEffectiveEnd : MaturityReview := {review with closing := .ended firstAgreement.contract.id (.known 725) .yes .unknown}
    review.earlyRequired.established ∧ review.earlyLowerBound = 7500 ∧
    review.waitsForRemainder.established ∧ review.claim.owedCents - review.earlyLowerBound = 2500 ∧
    missing.earlyRequired.established ∧ missing.earlyLowerBound = 5000 ∧ openGuard missing.waitsForRemainder ∧
    fullEarly.earlyRequired.established ∧ fullEarly.waitsForRemainder.established false ∧
    openGuard otherDebt.earlyRequired ∧
    (after.closing.afterEnd debt after.assessment availableFundsSource).established ∧
    after.earlyRequired.established false ∧ beforeEffectiveEnd.earlyRequired.established := by decide

theorem the_older_claims_of_the_manager_are_disconnected_from_the_other_spouses_exception :
    let payable : MaturityReview := {review with claim.direction := .toPool couple.first}
    let recoverable : MaturityReview := {review with claim.direction := .fromPool couple.first}
    supported payable.rules "verwalter-leistet-zum-gesamtgut-erst-nach-beendigung" ∧
    supported recoverable.rules "verwalter-kann-ersatz-aus-gesamtgut-erst-nach-beendigung-verlangen" ∧
    payable.earlyRequired.established false ∧ recoverable.earlyRequired.established false := by decide

#print axioms a_legal_endowment_uses_affirmed_parentage_and_measured_amounts_for_distinct_grounds
#print axioms actual_use_of_the_appropriately_identified_private_value_has_two_directions
#print axioms partial_payment_rest_assessment_and_identification_are_independent_of_actual_payment
#print axioms the_older_claims_of_the_manager_are_disconnected_from_the_other_spouses_exception


theorem proof_that_one_proposed_amount_is_wrong_does_not_refute_deferred_payment :
    let unavailable : MaturityReview := {review with available := some {liquid with special.establishedAvailable := .no}}
    let amountUnknown : MaturityReview := {review with available := some {liquid with special.establishedAvailable := .unknown}}
    let zero : MaturityReview := {review with available := some {liquid with special := ⟨0,.yes⟩}}
    let roleUnknown : MaturityReview := {review with rolesAtIncurrenceRemainApplicableToTiming := .unknown}
    let roleDisputed : MaturityReview := {review with rolesAtIncurrenceRemainApplicableToTiming := .disputed}
    unavailable.earlyLowerBound = 5000 ∧ unavailable.earlyRequired.established ∧
    openGuard unavailable.waitsForRemainder ∧
    openGuard amountUnknown.waitsForRemainder ∧
    zero.waitsForRemainder.established ∧ zero.claim.owedCents - zero.earlyLowerBound = 5000 ∧
    openGuard roleUnknown.earlyRequired ∧ openGuard roleUnknown.waitsForRemainder ∧
    (roleDisputed.earlyRequired.gaps.any (·.evidence == .disputed)) := by decide

theorem contradictory_evidence_of_closure_remains_disputed_before_a_payment_consequence :
    let contradictory : MaturityReview := {review with closing := .ended firstAgreement.contract.id ⟨.no,none⟩ .yes .no}
    let unknown : MaturityReview := {review with closing := .ended firstAgreement.contract.id ⟨.unknown,none⟩ .yes .no}
    let settled : MaturityReview := {review with closing := .ended firstAgreement.contract.id (.known 698) .yes .no}
    openGuard (contradictory.closing.afterEnd debt contradictory.assessment availableFundsSource) ∧
    ((contradictory.closing.afterEnd debt contradictory.assessment availableFundsSource).gaps.any (·.evidence == .disputed)) ∧
    openGuard (contradictory.beforeEnd availableFundsSource) ∧ openGuard contradictory.earlyRequired ∧
    openGuard unknown.earlyRequired ∧
    (settled.closing.afterEnd debt settled.assessment availableFundsSource).established ∧
    settled.earlyRequired.established false := by decide

#print axioms proof_that_one_proposed_amount_is_wrong_does_not_refute_deferred_payment
#print axioms contradictory_evidence_of_closure_remains_disputed_before_a_payment_consequence

end GermanLegalLean.BGB.IndependentSettlementMaturity
