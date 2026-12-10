import GermanLegalLean.Statutes.BGB.CommunitySoleDuties
import GermanLegalLean.Statutes.BGB.CommunitySpousesIndividualRights

namespace GermanLegalLean.BGB.IndependentCommunityDuties

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunitySoleManagement CommunitySoleDuties
open CommunitySpousesIndividualRights
open AdultCareAppointment
open KinshipAndParentage (Event)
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
private def noSoleAtRequest : SoleManagement := {manager with
  community.reviewedAt := 300
  arrangement := .noProvision .yes}
private def oldDemand : InformationDemand := ⟨"Altes Auskunftsverlangen F72",firstAgreement.contract.id,
  couple.second,couple.first,.known 300,.manager noSoleAtRequest,.yes,.yes⟩
private def becameSole : DutiesReview := ⟨manager,.request oldDemand⟩
private def conveyance : Transaction := ⟨manager,"Verkauf Y90","Akte T17",item.asset.id,.disposition,.no,.land item .yes,.excludesGiftFromPool .yes,.yes⟩
private def unapproved : UnapprovedTransaction :=
  ⟨manager,conveyance.id,couple.first,.known 660,740,.managerTransaction conveyance (.expresslyMissing .yes) .yes,.yes⟩
private def subject := "Isolierter Sachwert des verkauften Ackers ohne Preisforderung"
private def before : PoolValue := ⟨firstAgreement.contract.id,subject,630,50000,.yes⟩
private def after : PoolValue := ⟨firstAgreement.contract.id,subject,700,0,.yes⟩
private def totalNetBalanceBefore := 82500
private def totalNetBalanceAfter := 82500
private def allegedLoss : LossReview := ⟨manager,conveyance.id,subject,before,after,740,.isolatedGrossValuation,.yes,.yes,.no,.causedByAct unapproved,.unknown⟩

private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def supported (rows : List (Branch String)) (id : String) : Bool := rows.any (fun r => r.id == id && r.supported)
private def inherited : PersonalMatter := ⟨"Erbschaft B82",couple.second,.known 290,.yes⟩
private def inheritance : PersonalDecision := ⟨manager,couple.second,.succession .inheritance .acceptance inherited,.yes⟩
private def inventory : PersonalDecision := {inheritance with action := .recordInventory .inheritance inherited}
private def application : PendingProceeding := ⟨manager,couple.second,"Verfahren gegen den Verkäufer D71",.known 150,.yes,.unknown,.yes⟩
private def enriched : PoolGain := ⟨unapproved,"Dritte Anspruchstellerin Alva","Rückzugebende Sache S38",.known 691,.yes,.yes,
  .returnAsset "Rückzugebende Sache S38" .yes⟩
private def court := "Betreuungsgericht Potsdam"
private def caseScope : CaseRef := ⟨"Neue Akte J32",couple.first,660⟩
private def propertyOffice : Area := .ordinary "Gerichtlich zugewiesene Verwaltung der Masse Z67"
private def courtEvent (id receiving : String) (when : Tick) : CaseEvent :=
  ⟨caseScope.docket,caseScope.person,id,court,receiving,"Beschluss B4",Event.known when,.yes⟩
private def officeFor (holder : String) : AdultCareAppointment.Scope.Facts := {
  order := {
    context := caseScope
    court
    reference := "Beschluss B4"
    holder
    issued := courtEvent "Erlass Q37" "Akte" 535
    appointsThisHolderInThisCase := .yes
    notice := .ordinary (courtEvent "Wirksame Bekanntgabe A61" holder 554)}
  assignments := [⟨propertyOffice,.yes,.no⟩]
  completeAssignmentList := .yes
  effectBasis := .ordinary ⟨{caseScope with asOf := 535},court,"Beschluss B4","Erlass Q37",some 51,.yes⟩
  stillOperativeInThisCase := .yes}
private def care (holder : String) : CarerRepresentation :=
  ⟨manager,⟨officeFor holder,propertyOffice,"Verwaltungsschritt für das bezeichnete Gesamtgut", "",.yes⟩,firstAgreement.contract.id,.yes⟩

theorem the_other_spouse_decides_their_own_inheritance_but_an_inventory_is_not_for_a_legacy :
    inheritance.independent.established ∧
    supported inheritance.rules "keine-verwalterzustimmung-zur-erbrechtlichen-entscheidung" ∧
    {inheritance with principal := couple.first}.independent.established false ∧
    {inheritance with action := .succession .legacy .renunciation inherited}.independent.established ∧
    inventory.independent.established ∧
    {inventory with action := .recordInventory .legacy inherited}.independent.established false ∧
    {inheritance with action := .waiveAccruedGains {inherited with id := "Eigener Anspruch aus dem Zugewinn"}}.independent.established ∧
    {inheritance with action := .refuseOffer {inherited with id := "Angebot an andere Person",holder := "Fremd"}}.independent.established false := by decide

theorem continuation_requires_the_same_proceeding_at_the_start_of_this_community :
    application.independent.established ∧
    {application with pendingBegan := .known 180}.independent.established false ∧
    openGuard {application with pendingBegan := .known 165}.independent ∧
    {application with pendingBegan := .known 165,pendingWhenCommunityBeganIfSameTick := .yes}.independent.established ∧
    {application with stillSamePendingProceeding := .no}.independent.established false := by decide

theorem enrichment_of_the_fund_does_not_itself_prove_the_duty_to_restore :
    enriched.basis.established ∧ enriched.restoration.established ∧
    openGuard {enriched with restitution := .unknown}.restoration ∧
    {enriched with receivedForSamePool := .no}.restoration.established false ∧
    {enriched with received := .known 659}.restoration.established false ∧
    {enriched with restitution := .compensateValue 10000 .yes}.restoration.established ∧
    {enriched with restitution := .noRestitution .yes}.restoration.established false := by decide

theorem proper_administration_and_general_notification_do_not_follow_from_a_request :
    let withoutRequest : DutiesReview := ⟨manager,.noRequest .yes⟩
    let openRequest : DutiesReview := ⟨manager,.unknown⟩
    supported withoutRequest.rules "gesamtgut-ist-ordnungsgemaess-zu-verwalten" ∧
    supported openRequest.rules "verwalter-hat-anderen-ehegatten-zu-unterrichten" ∧
    withoutRequest.mustAnswer.established false ∧ openGuard openRequest.mustAnswer := by decide

theorem the_other_spouse_can_be_the_distinct_properly_appointed_carer_within_the_scope :
    (care couple.second).applies.established ∧ (care "Unabhängiger Betreuer Brecht").applies.established ∧
    supported (care couple.second).rules "vertretungspflicht-gilt-auch-fuer-den-anderen-ehegatten-als-betreuer" ∧
    !supported (care "Unabhängiger Betreuer Brecht").rules "vertretungspflicht-gilt-auch-fuer-den-anderen-ehegatten-als-betreuer" ∧
    ({care couple.second with isRightOrDutyFromThisManagement := .no}.applies).established false ∧
    ({care couple.second with matter.office.stillOperativeInThisCase := .no}.applies).established false := by decide

theorem a_request_from_a_joint_phase_does_not_automatically_bind_the_future_sole_manager :
    let thenManager : SoleManagement := {manager with community.reviewedAt := 300}
    let newDemand : InformationDemand := {oldDemand with addresseeAtReceipt := .manager thenManager}
    let transitioned : InformationDemand := {oldDemand with addresseeAtReceipt := .priorArrangement .yes}
    let transitionUnknown : InformationDemand := {oldDemand with addresseeAtReceipt := .priorArrangement .unknown}
    let expired : InformationDemand := {newDemand with stillOperativeInThisReview := .no}
    (noSoleAtRequest.authority informationSource).established false ∧
    becameSole.mustAnswer.established false ∧
    (DutiesReview.mustAnswer ⟨manager,.request newDemand⟩).established ∧
    (DutiesReview.mustAnswer ⟨manager,.request transitioned⟩).established ∧
    openGuard (DutiesReview.mustAnswer ⟨manager,.request transitionUnknown⟩) ∧
    (DutiesReview.mustAnswer ⟨manager,.request expired⟩).established false := by decide

theorem compensable_loss_offsets_actual_value_remaining_in_the_entire_pool :
    let equal : LossReview := {allegedLoss with
      before.netCents := totalNetBalanceBefore
      after.netCents := totalNetBalanceAfter
      measure := .entirePool .yes}
    let missingConsideration : LossReview := {allegedLoss with measure := .localized 20000 .unknown}
    let netShortfall : LossReview := {allegedLoss with measure := .localized 20000 .yes}
    let paid : LossReview := {allegedLoss with measure := .localized 55000 .yes}
    openGuard (allegedLoss.loss culpableLossSource) ∧
    !allegedLoss.rule.supported ∧
    equal.decrease = 0 ∧
    (equal.loss culpableLossSource).established false ∧
    openGuard (missingConsideration.loss culpableLossSource) ∧
    netShortfall.decrease = 30000 ∧ netShortfall.rule.supported ∧
    paid.decrease = 0 ∧
    paid.unauthorized.established false := by decide

theorem approval_after_action_keeps_the_initial_defect_and_the_separate_internal_redress_as_distinct_questions :
    let value : LossReview := {allegedLoss with measure := .localized 20000 .yes}
    let later : UnapprovedTransaction := {unapproved with basis := .managerTransaction conveyance (.expresslyMissing .yes) .no}
    let openEffect : LossReview := {value with legalTransaction := .causedByAct later}
    let survives : LossReview := {openEffect with anyLaterApprovalLeavesSpecialRedressIntact := .yes}
    let extinguished : LossReview := {openEffect with anyLaterApprovalLeavesSpecialRedressIntact := .no}
    let independentlyCulpable : LossReview := {extinguished with managerCulpableForLoss := .yes}
    value.unauthorized.established ∧
    (later.atUndertaking unauthorizedLossSource).established ∧
    openGuard openEffect.unauthorized ∧
    survives.unauthorized.established ∧
    extinguished.unauthorized.established false ∧
    independentlyCulpable.culpable.established ∧
    independentlyCulpable.rule.supported ∧
    {enriched with transaction := later}.restoration.established false := by decide

#print axioms a_request_from_a_joint_phase_does_not_automatically_bind_the_future_sole_manager
#print axioms compensable_loss_offsets_actual_value_remaining_in_the_entire_pool
#print axioms approval_after_action_keeps_the_initial_defect_and_the_separate_internal_redress_as_distinct_questions

#print axioms the_other_spouse_decides_their_own_inheritance_but_an_inventory_is_not_for_a_legacy
#print axioms continuation_requires_the_same_proceeding_at_the_start_of_this_community
#print axioms enrichment_of_the_fund_does_not_itself_prove_the_duty_to_restore
#print axioms proper_administration_and_general_notification_do_not_follow_from_a_request
#print axioms the_other_spouse_can_be_the_distinct_properly_appointed_carer_within_the_scope

end GermanLegalLean.BGB.IndependentCommunityDuties
