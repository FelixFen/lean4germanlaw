import GermanLegalLean.Statutes.BGB.CommunityJointTermination

namespace GermanLegalLean.Verification.IndependentJointTermination

open GermanLegalLean.BGB

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityJointManagement CommunityJointTermination
open CommunityTerminationPowers (MaintenanceThreat PoolBalance AcquisitionThreat)
open CommunityTerminationEffects (JudicialTermination EndKnowledge)
open AdultCareDutiesAndWishes (Matter)
open AdultCareAppointment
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
private def petition : PetitionReview :=
  {management := joint 405,application := "Antrag F17",applicant := spouses.first,other := spouses.second}
private def poolLitigation : JointActionReview :=
  ⟨joint 311,"Vertretungshandlung J12",.litigation "Gerichtsverfahren 8 C 106/26" .yes,none⟩
private def danger : ManagementActThreat :=
  ⟨petition.application,poolLitigation.id,petition.other,petition.applicant,"Gefährdetes Gestaltungsrecht V66",
   .known 311,joint 311,.by1450 poolLitigation .yes,.yes,.yes⟩
private def byOne : PetitionReview := {petition with unilateral := some danger}
private def affirmedJointAct : JointActionReview :=
  {poolLitigation with participation := some ⟨poolLitigation.id,contract.id,spouses.first,spouses.second,311,.yes⟩}
private def refused : PersistentRefusal :=
  ⟨petition.application,petition.other,"Wiederholt verweigerte Zustimmung zur notwendigen Dachsanierung",.known 318,joint 318,.yes,.yes,.yes⟩
private def disregardedMaintenance : MaintenanceThreat :=
  ⟨petition.application,petition.other,"Genau geprüfte Unterhaltspflicht F41",.known 319,.yes,.yes,.yes⟩
private def balance : PoolBalance := ⟨contract.id,405,138000,175000,.yes⟩
private def acquisition : AcquisitionThreat :=
  ⟨petition.application,balance,spouses.second,88000,"Spätere und erheblich gefährdete Anschaffung R14",
    spouses.first,.yes,.yes,.yes,.yes,.unknown⟩

private def court := "Familiengericht Wald"
private def carer := "Carolin Beck"
private def careContext : CaseRef := ⟨"Betreuung G82",spouses.second,405⟩
private def area : Area := .ordinary "Wahrnehmung des konkreten Auseinandersetzungsrechts"
private def orderEvent (id recipient : String) (atTime : Tick) : CaseEvent :=
  ⟨careContext.docket,careContext.person,id,court,recipient,"Betreuerbestellung F7",.known atTime,.yes⟩
private def appointment : CourtOrder :=
  {context := careContext,court := court,reference := "Betreuerbestellung F7",holder := carer,
   issued := orderEvent "Tatsächlicher Erlass E10" "Akte" 312,appointsThisHolderInThisCase := .yes,
   notice := .ordinary (orderEvent "Wirksame Bekanntgabe B14" carer 325)}
private def office : Scope.Facts :=
  { order := appointment
    assignments := [⟨area,.yes,.no⟩]
    completeAssignmentList := .yes
    effectBasis := .ordinary ⟨{careContext with asOf := 312},court,appointment.reference,appointment.issued.eventId,some 77,.yes⟩
    stillOperativeInThisCase := .yes }
private def matter : Matter := ⟨office,area,"Auseinandersetzungsrecht H84","",.yes⟩
private def covered := CoveredRight.mk petition.application matter.question matter .yes .yes
private def decision : JudicialTermination :=
  ⟨petition.management.community,court,petition.application,"Rechtsgestaltender Beschluss H53",.known 446,.known 490,.yes,.yes,.unknown⟩
private def termination : JointTermination := ⟨petition.management,decision,.yes⟩
private def partner := "Person D. Koch"
private def target : ProtectedSituation := .transaction "Geschäft F38" (.known 525) .yes
private def knowledge : EndKnowledge := ⟨decision.order,target.id,partner,525,.yes,.no⟩
private def forPartner : ThirdReview := ⟨termination,spouses.first,partner,target,700,.yes,some knowledge,.excluded .yes⟩
private def judgment : ProtectedSituation :=
  .judgment "Urteil R90" "11 C 89/26" (.known 540) (.known 590) (.known 619) .yes
private def forJudgment : ThirdReview :=
  {forPartner with target := judgment,knowledge := some {knowledge with target := judgment.id,atTime := 540}}
private def isOpen (g : Guard) : Bool := !g.established && !g.established false
private def disputes (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)
private def supported (rs : List (Branch String)) (id : String) : Bool := rs.any (fun r => r.id == id && r.supported)

theorem joint_only_power_and_rights_of_this_applicant_open_the_management_ground :
    byOne.unilateralGround.established ∧ byOne.mayFile.established ∧
    ({byOne with unilateral := some {danger with cooperation := .by1450 poolLitigation .no}}.unilateralGround).established false ∧
    ({byOne with unilateral := some {danger with actByOtherWithoutApplicantsParticipation := .no}}.unilateralGround).established false ∧
    isOpen ({byOne with unilateral := some {danger with substantialDangerToThisFutureRight := .unknown}}.unilateralGround) ∧
    ({byOne with unilateral := some {danger with affected := spouses.second}}.unilateralGround).established false := by decide

/-- Gegenprobe: Derselbe Vorgang soll gleichzeitig gemeinschaftlich und ohne Beteiligung der Antragstellerin erfolgt sein. -/
theorem inconsistent_participation_facts_leave_just_this_ground_in_dispute :
    let inconsistent := {byOne with unilateral := some {danger with cooperation := .by1450 affirmedJointAct .yes}}
    affirmedJointAct.actedTogether.established ∧
    isOpen inconsistent.unilateralGround ∧ disputes inconsistent.unilateralGround ∧
    ({inconsistent with persistent := some refused}.mayFile).established ∧
    byOne.unilateralGround.established := by decide

theorem persistent_refusal_and_actual_maintenance_breach_are_distinct_grounds :
    ({petition with persistent := some refused}.mayFile).established ∧
    ({petition with familySupport := some disregardedMaintenance}.mayFile).established ∧
    isOpen ({petition with persistent := some {refused with persistentlyDeclinesCooperation := .unknown}}.refusalGround) ∧
    ({petition with persistent := some {refused with withoutSufficientReason := .no}}.refusalGround).established false ∧
    ({petition with familySupport := some {disregardedMaintenance with managerBreachedExactlyThisDuty := .no}}.maintenanceGround).established false ∧
    isOpen ({petition with familySupport := some {disregardedMaintenance with substantiallyEndangeredFutureMaintenance := .unknown}}.maintenanceGround) := by decide

theorem exact_shortfall_and_explicit_attribution_control_the_acquisition_ground :
    balance.shortfall = 37000 ∧
    ({petition with acquisition := some acquisition}.acquisitionGround).established ∧
    ({petition with acquisition := some {acquisition with balance.poolAssetsCents := 179000}}.acquisitionGround).established false ∧
    ({petition with acquisition := some {acquisition with chargedToDebtorBetweenSpouses := .no}}.acquisitionGround).established false ∧
    isOpen ({petition with acquisition := some {acquisition with acquiring := spouses.second}}.acquisitionGround) ∧
    ({petition with acquisition := some {acquisition with acquiring := spouses.second,otherSpousesAcquisitionQualifiesForThisPetition := .yes}}.acquisitionGround).established := by decide

theorem guardianship_scope_must_cover_the_other_spouses_concrete_right :
    ({petition with care := some covered}.careGround).established ∧
    isOpen ({petition with care := some {covered with right := "Ein sachfremdes Recht"}}.careGround) ∧
    ({petition with care := some {covered with rightArisesFromExactlyThisCommunity := .no}}.careGround).established false ∧
    isOpen ({petition with care := some {covered with assignedCareConcernsExerciseOfExactlyThisRight := .unknown}}.careGround) := by decide

theorem prospective_separation_is_bound_to_finality_of_this_termination :
    (termination.closesBy 489).established false ∧ (termination.closesBy 490).established ∧
    supported (termination.rules 490) "guetertrennung-ab-rechtskraft-der-aufhebung-nach-1469" ∧
    isOpen (({termination with decision.becameFinal := {}}).closesBy 490) ∧
    disputes (({termination with decision.becameFinal := .known 395}).closesBy 490) ∧
    isOpen (({termination with decision.precedingCommunity.reviewedAt := 407}).closesBy 490) := by decide

theorem creditor_publicity_uses_transaction_or_pendency_and_not_later_knowledge :
    forPartner.effective.established ∧ forJudgment.effective.established ∧
    isOpen ({forJudgment with knowledge := some {knowledge with target := judgment.id,atTime := 590}}.effective) ∧
    isOpen ({forPartner with knowledge := some {knowledge with third := "Unbeteiligte weitere Partei"}}.effective) ∧
    disputes ({forPartner with knowledge := some {knowledge with grosslyNegligentlyUnaware := .yes}}.effective) ∧
    ({forPartner with target := .transaction target.id (.known 487) .yes,knowledge := some {knowledge with atTime := 487}}.effective).established false := by decide

#print axioms joint_only_power_and_rights_of_this_applicant_open_the_management_ground
#print axioms inconsistent_participation_facts_leave_just_this_ground_in_dispute
#print axioms persistent_refusal_and_actual_maintenance_breach_are_distinct_grounds
#print axioms exact_shortfall_and_explicit_attribution_control_the_acquisition_ground
#print axioms guardianship_scope_must_cover_the_other_spouses_concrete_right
#print axioms prospective_separation_is_bound_to_finality_of_this_termination
#print axioms creditor_publicity_uses_transaction_or_pendency_and_not_later_knowledge

end GermanLegalLean.Verification.IndependentJointTermination
