import GermanLegalLean.Statutes.BGB.CommunityJointManagement

namespace GermanLegalLean.BGB.IndependentJointManagement

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunitySoleManagement
open CommunityJointManagement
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
private def openGuard (g : Guard) : Bool := !g.established && !g.established false
private def supported (rows : List (Branch String)) (id : String) : Bool := rows.any (fun r => r.id == id && r.supported)
private def joint : JointManagement := ⟨generalReview,.noProvision .yes⟩
private def priorSole : SoleManagement :=
  ⟨{generalReview with reviewedAt := 330},.sole couple.first "Frühere Regelung A36" .yes,couple.first,couple.second⟩
private def jointAtFirstStage : JointManagement :=
  ⟨priorSole.community,priorSole.arrangement⟩
private def thing : Classification := ⟨generalReview,
  ⟨couple,firstAgreement.contract.id,"Druckmaschine P12",couple.first,"Gemeinschaftliches Eigentum",.initial .yes,.yes,.yes,.yes⟩,
  [],.yes⟩
private def disposition : JointActionReview := ⟨joint,"Verfügung S73",.disposition thing,
  some ⟨"Verfügung S73",firstAgreement.contract.id,couple.first,couple.second,660,.yes⟩⟩
private def possession : JointActionReview := ⟨joint,"Besitz an P12",.possession thing .yes,none⟩
private def notice : JointDeclaration := ⟨joint,"Erklärung an beide persönlich B83",couple.first,.known 649,.yes,some {joint with community.reviewedAt := 649}⟩
private def cooperation : CooperationReview := ⟨joint,couple.first,couple.second,"Reparatur des Gemeinschaftsdachs",.yes⟩
private def petition : JointCourtPetition := ⟨joint,.poolTransaction .yes,"Auftragsvergabe Dachhandwerk",
  couple.first,couple.second,"Familiengericht Senftenberg","Antrag E89",.known 623,.whileJointlyManaged {joint with community.reviewedAt := 623},.yes,.yes,.yes,.yes⟩

theorem joint_authority_an_actual_joint_act_and_joint_possession_are_distinct :
    let missing : JointActionReview := {disposition with participation := none}
    let litigation : JointActionReview := {disposition with subject := .litigation "Gesamtgutsakte D22" .yes}
    disposition.jointPower.established ∧ disposition.actedTogether.established ∧
    missing.jointPower.established ∧ openGuard missing.actedTogether ∧
    litigation.jointPower.established ∧
    ({litigation with subject := .litigation "Nicht das Gesamtgut betreffend" .no}.jointPower).established false ∧
    possession.jointPower.established ∧
    ({possession with subject := .possession thing .no}.jointPower).established false := by decide

theorem one_eligible_addressee_is_not_a_proof_of_actual_dispatch :
    let candidate : JointDeclaration := {notice with emitted := ⟨.unknown,none⟩,managementAtEmission := none}
    let unrelated : JointDeclaration := {notice with addressee := "Gehilfe des Ehegatten"}
    notice.fulfillsAddresseeRequirement.established ∧
    ({notice with addressee := couple.second}.fulfillsAddresseeRequirement).established ∧
    candidate.sufficientRecipient.established ∧
    openGuard candidate.fulfillsAddresseeRequirement ∧
    unrelated.sufficientRecipient.established false ∧
    ({notice with mustBeAddressedToTheTwoSpouses := .no}.sufficientRecipient).established false := by decide

theorem duty_to_cooperate_and_possibility_of_judicial_substitution_have_separate_conditions :
    let reverse : CooperationReview := {cooperation with actor := couple.second,beneficiary := couple.first}
    let litigation : JointCourtPetition := {petition with cause := .poolLitigation .yes}
    let personal : JointCourtPetition := {petition with cause := .personalTransaction .yes .yes}
    cooperation.obliged.established ∧ reverse.obliged.established ∧
    ({cooperation with neededForProperManagementOfThisPool := .no}.obliged).established false ∧
    ({cooperation with beneficiary := couple.first}.obliged).established false ∧
    petition.replacement.established ∧ litigation.replacement.established ∧ personal.replacement.established ∧
    ({personal with cause := .personalTransaction .yes .no}.replacement).established false ∧
    ({petition with withoutSufficientReason := .no}.replacement).established false ∧
    ({petition with competentFamilyCourt := .no}.replacement).established false ∧
    openGuard ({petition with identicalApprovalIsNecessaryAndWasRefused := .unknown}.replacement) := by decide

#print axioms joint_authority_an_actual_joint_act_and_joint_possession_are_distinct
#print axioms one_eligible_addressee_is_not_a_proof_of_actual_dispatch
#print axioms duty_to_cooperate_and_possibility_of_judicial_substitution_have_separate_conditions


theorem actual_declaration_uses_management_at_its_own_time_including_any_contradictory_records :
    let earlierSole : JointDeclaration := {notice with
      emitted := .known 330
      managementAtEmission := some jointAtFirstStage}
    let periodBeforeCommunity : JointManagement := {joint with community.reviewedAt := 150}
    let beforeCommunity : JointDeclaration := {notice with
      emitted := .known 150
      managementAtEmission := some periodBeforeCommunity}
    let noPastProof : JointDeclaration := {earlierSole with managementAtEmission := none}
    let conflict : JointDeclaration := {notice with
      emitted := .known 660
      managementAtEmission := some {jointAtFirstStage with community.reviewedAt := 660}}
    notice.fulfillsAddresseeRequirement.established ∧
    earlierSole.sufficientRecipient.established ∧
    earlierSole.fulfillsAddresseeRequirement.established false ∧
    beforeCommunity.fulfillsAddresseeRequirement.established false ∧
    openGuard noPastProof.fulfillsAddresseeRequirement ∧
    openGuard conflict.fulfillsAddresseeRequirement ∧
    (conflict.fulfillsAddresseeRequirement.gaps.any (·.evidence == .disputed)) := by decide

theorem application_during_the_community_or_confirmed_legal_continuity_can_support_substitution :
    let beforeCommunity : JointManagement := {joint with community.reviewedAt := 155}
    let notApplicable : JointCourtPetition := {petition with
      filed := .known 155
      legalFilingContext := .whileJointlyManaged beforeCommunity}
    let pending : JointCourtPetition := {notApplicable with legalFilingContext := .earlier .unknown}
    let continued : JointCourtPetition := {notApplicable with legalFilingContext := .earlier .yes}
    let rejected : JointCourtPetition := {notApplicable with legalFilingContext := .earlier .no}
    petition.replacement.established ∧
    notApplicable.replacement.established false ∧
    openGuard pending.replacement ∧
    continued.replacement.established ∧
    rejected.replacement.established false := by decide

#print axioms actual_declaration_uses_management_at_its_own_time_including_any_contradictory_records
#print axioms application_during_the_community_or_confirmed_legal_continuity_can_support_substitution

end GermanLegalLean.BGB.IndependentJointManagement
