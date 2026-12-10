import GermanLegalLean.Statutes.BGB.CommunitySoleManagement

namespace GermanLegalLean.Verification.IndependentSolePropertyManagement

open GermanLegalLean GermanLegalLean.BGB
open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunitySoleManagement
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
private def futureTaking : ManagementReview := ⟨manager,"Beabsichtigte Besitznahme eines konkreten Gegenstands",.possession item,⟨.no,none⟩,.no,.yes⟩
private def prior : OriginalPromise :=
  ⟨couple,"Angegebener Zusammenhang Z2","Zusage vor Entstehung der Gütergemeinschaft",couple.first,.known 152,.entirePool,.outsideThisCommunity .no,.yes⟩
private def land : Transaction :=
  ⟨manager,"Übereignung des Grundstücks",prior.series,item.asset.id,.disposition,.no,.land item .yes,.excludesGiftFromPool .yes,.yes⟩
private def performance : Transaction := {land with
  id := "Erfüllung des zugeordneten Versprechens"
  wholePoolAffected := .yes
  stage := .performance prior .yes}
private def unauthorizedCourt : CourtMotion :=
  ⟨couple,land.id,couple.first,couple.second,"Privates Schiedsgericht R23","Antrag A51",.known 555,.no,.yes,.yes,.yes,.neither,.no⟩

private def supported (rs : List (Branch String)) (id : String) : Bool := rs.any (fun r => r.id == id && r.supported)

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def undertaking : Transaction := {land with id := "Verpflichtung zur Übereignung",stage := .undertaking}
private def authorization : PriorAssent := ⟨couple,land.id,couple.second,.known 620,.yes⟩
private def wholePool : Transaction := {undertaking with
  wholePoolAffected := .yes
  protectedAsset := .outside .yes}
private def landGift : Transaction := {land with gift := .described ⟨item,.yes,.yes,.no⟩}
private def newAsset : Classification := {item with asset.id := "Schiff W1"}
private def ship : Transaction := {land with
  id := "Übereignung des Schiffs"
  target := newAsset.asset.id
  protectedAsset := .ship newAsset .yes}
private def gift : Transaction := {ship with
  protectedAsset := .outside .yes
  gift := .described ⟨newAsset,.yes,.no,.no⟩}
private def giftFulfilled : Transaction := {gift with
  stage := .performance {prior with promised := .known 265,content := .giftNotAboutPool,origin := .outsideThisCommunity .yes} .yes}
private def ordinaryMotion : CourtMotion := {unauthorizedCourt with
  court := "Familiengericht Potsdam"
  familyCourtCompetentForMotion := .yes}

theorem priority_of_agreed_sole_management_does_not_authorize_the_other_spouse :
    (manager.authority possessionSource).established ∧
    ({manager with manager := couple.second,other := couple.first}.authority possessionSource).established false ∧
    ({manager with arrangement := .noProvision .yes}.authority possessionSource).established false ∧
    openGuard ({manager with arrangement := .unknown}.authority possessionSource) := by decide

theorem disposition_and_undertaking_about_land_require_independently_applicable_assent :
    (land.assetDisposition plotDispositionSource true).established ∧
    (undertaking.assetCommitment plotCommitmentSource true).established ∧
    (land.clearOfConsentLimits (some authorization)).established ∧
    ({authorization with transaction := land.id}.covers undertaking plotCommitmentSource).established false ∧
    ({authorization with author := couple.first}.covers land plotDispositionSource).established false ∧
    openGuard (land.clearOfConsentLimits none) := by decide

theorem missing_ship_entry_does_not_remove_consent_for_the_entire_pool :
    (ship.assetDisposition shipSource false).established ∧
    ({ship with protectedAsset := .ship newAsset .no}.assetDisposition shipSource false).established false ∧
    openGuard ({ship with protectedAsset := .ship newAsset .unknown}.assetDisposition shipSource false) ∧
    {wholePool with protectedAsset := .ship newAsset .no,target := newAsset.asset.id}.requiresConsent.established := by decide

theorem moral_duty_for_a_gift_does_not_remove_a_parallel_land_transfer_restriction :
    landGift.giftException.established ∧ landGift.giftConsent.established false ∧ landGift.requiresConsent.established ∧
    gift.giftConsent.established ∧ giftFulfilled.giftConsent.established ∧
    (giftFulfilled.giftPerformance false).established ∧ (giftFulfilled.giftPerformance true).established false := by decide

theorem unjustified_refusal_and_absence_with_danger_each_support_the_precise_court_route :
    (ordinaryMotion.available land).established ∧
    ({ordinaryMotion with
      refusedWithoutGoodReason := .no
      prevented := .absence
      dangerFromDelay := .yes
     }.available land).established ∧
    ({ordinaryMotion with
      refusedWithoutGoodReason := .no
      prevented := .illness
      dangerFromDelay := .no
     }.available land).established false ∧
    ({ordinaryMotion with necessaryForProperManagement := .no}.available land).established false ∧
    ({ordinaryMotion with transaction := gift.id}.available gift).established false := by decide

#print axioms priority_of_agreed_sole_management_does_not_authorize_the_other_spouse
#print axioms disposition_and_undertaking_about_land_require_independently_applicable_assent
#print axioms missing_ship_entry_does_not_remove_consent_for_the_entire_pool
#print axioms moral_duty_for_a_gift_does_not_remove_a_parallel_land_transfer_restriction
#print axioms unjustified_refusal_and_absence_with_danger_each_support_the_precise_court_route

private def tookPossession : ManagementReview := {futureTaking with
  performed := .known generalReview.reviewedAt
  performedByManagerForThisPool := .yes}
private def triedEarly : OriginalPromise := {prior with
  origin := .inThisCommunity {manager with community.reviewedAt := 152}}
private def correctPromise : OriginalPromise := {prior with
  promised := .known 290
  origin := .inThisCommunity {manager with community.reviewedAt := 290}}

theorem prospective_authority_does_not_require_actual_possession_or_purport_to_prove_actual_action :
    (futureTaking.power possessionSource).established ∧
    (futureTaking.relates possessionSource).established false ∧
    supported futureTaking.rules "verwalter-kann-gesamtgut-in-besitz-nehmen" ∧
    !supported futureTaking.rules "anderer-ehegatte-durch-verwaltungshandlung-persoenlich-unverpflichtet" ∧
    supported tookPossession.rules "anderer-ehegatte-durch-verwaltungshandlung-persoenlich-unverpflichtet" := by decide

theorem the_earlier_unauthorized_promise_needs_the_same_operative_community_at_its_own_time :
    openGuard performance.wholePerformance ∧
    {performance with stage := .performance triedEarly .yes}.wholePerformance.established false ∧
    {performance with stage := .performance correctPromise .yes}.wholePerformance.established ∧
    openGuard ({giftFulfilled with
      stage := .performance {prior with content := .giftNotAboutPool,origin := .outsideThisCommunity .unknown} .yes
     }.giftPerformance false) := by decide

theorem the_court_qualification_is_independent_of_identification_and_necessity :
    (ordinaryMotion.available land).established ∧
    (unauthorizedCourt.available land).established false ∧
    openGuard ({ordinaryMotion with familyCourtCompetentForMotion := .unknown}.available land) := by decide

#print axioms prospective_authority_does_not_require_actual_possession_or_purport_to_prove_actual_action
#print axioms the_earlier_unauthorized_promise_needs_the_same_operative_community_at_its_own_time
#print axioms the_court_qualification_is_independent_of_identification_and_necessity

end GermanLegalLean.Verification.IndependentSolePropertyManagement
