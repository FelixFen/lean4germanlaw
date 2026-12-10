import GermanLegalLean.Statutes.BGB.CommunitySoleExceptionalPowers

namespace GermanLegalLean.BGB.IndependentExceptionalCommunityManagement

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunitySoleManagement CommunitySoleExceptionalPowers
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
private def emergency : EmergencyReview := ⟨manager,couple.second,"Notmaßnahme Q54",.transaction "Abwendung der Zerstörung des Ackerzugangs",
  .absence,.yes,.yes,.yes⟩
private def personalReview : PersonalAffairReview := ⟨manager,"Persönlicher Rechtsakt Y31","Erhalt der eigenen notwendigen Arbeitsgrundlage",
  couple.second,"Familiengericht J28","Antrag A8",.known 620,.yes,.yes,.yes,.yes,.yes⟩
private def venture : Enterprise := ⟨manager,"Betrieb Z72",couple.second,"Selbstständiges Handwerksgeschäft",.known 236,.yes⟩
private def permitted : ManagerConsent := ⟨couple.first,venture.id,"Einwilligung P52",.known 231,.yes⟩
private def awareness : ManagerAwareness := ⟨couple.first,venture.id,.known 273,.yes⟩
private def explicit : BusinessReview := ⟨venture,some permitted,.yes,none,[],[],.yes⟩
private def implicit : BusinessReview := ⟨venture,none,.yes,some awareness,[],[],.yes⟩
private def salesParty := "Holzhandel Schmidt"
private def contractDeal : BusinessAction := ⟨venture.id,venture.operator,salesParty,"Geschäft M1",.transaction,.yes⟩
private def lawsuit : BusinessAction := {contractDeal with matter := .litigation}
private def rival : BusinessAction := {contractDeal with third := "Holzhandel Weiß"}
private def inward : BusinessAction := {contractDeal with matter := .unilateral couple.second}
private def restriction : RestrictiveAct := ⟨venture.id,manager.manager,"Wirksamer Einspruch gegen Fortführung",.objection,.known 480,.yes⟩
private def publicity : ExternalOpposition := ⟨restriction.id,salesParty,contractDeal.id,
  .transaction contractDeal.id (.known 660) .yes,.checked 660 .yes .no,.excluded .yes,.yes⟩
private def publicReview : BusinessReview := {implicit with restrictions := [restriction],publicity := [publicity]}
private def checkedJudgment : ExternalOpposition := {publicity with
  externalSubject := .judgment lawsuit.id "Urteilsakte D29" (.known 660) (.known 680) (.known 710) .yes}

theorem emergency_authority_identifies_the_other_spouse_the_specific_obstruction_and_the_danger :
    emergency.authorized.established ∧
    {emergency with undertaking := .lawsuit "Beschleunigtes Verfahren um den gemeinschaftlichen Anspruch"}.authorized.established ∧
    supported emergency.rules "notverwaltung-kann-im-eigenen-namen-erfolgen" ∧
    supported emergency.rules "notverwaltung-kann-im-namen-des-verwalters-erfolgen" ∧
    {emergency with actor := couple.first}.authorized.established false ∧
    {emergency with managerPrevented := .neither}.authorized.established false ∧
    openGuard {emergency with dangerIfThisMeasureIsDelayed := .unknown}.authorized := by decide

theorem judicial_substitution_for_personal_affairs_is_not_the_emergency_power :
    personalReview.courtPower.established ∧
    {personalReview with familyCourtCompetentForApplication := .no}.courtPower.established false ∧
    {personalReview with cannotAffectPoolWithoutThisConsent := .no}.courtPower.established false ∧
    openGuard {personalReview with transactionNeededForProperPersonalBusiness := .unknown}.courtPower ∧
    {personalReview with managerRefusedConsentWithoutGoodReason := .no}.courtPower.established false := by decide

theorem business_activity_covers_its_own_deal_and_operator_but_not_a_private_purchase :
    (explicit.dispenses contractDeal).established ∧
    (explicit.dispenses {contractDeal with arisesOutOfThisBusinessOperation := .no}).established false ∧
    (explicit.dispenses lawsuit).established ∧
    supported (explicit.rules inward) "einseitiges-geschaeft-an-betreibenden-ehegatten-gerichtet" ∧
    !supported (explicit.rules {inward with matter := .unilateral couple.first})
      "einseitiges-geschaeft-an-betreibenden-ehegatten-gerichtet" := by decide

theorem tacit_permission_needs_knowledge_and_absence_of_internal_objection :
    implicit.tacit.established ∧
    openGuard {implicit with oppositionHistoryComplete := .unknown}.tacit ∧
    publicReview.tacit.established false ∧
    {implicit with awareness := some {awareness with knowsTheOtherOperatesThisIndependentBusiness := .no}}.tacit.established false := by decide

theorem evidence_of_publicity_for_one_customer_does_not_answer_for_a_different_customer :
    (publicReview.publicEffect contractDeal).established ∧
    (publicReview.dispenses contractDeal).established false ∧
    openGuard (publicReview.publicEffect rival) ∧
    openGuard (publicReview.dispenses rival) ∧
    ({publicReview with publicity := [{publicity with knowledge := .checked 660 .no .no}]}.dispenses contractDeal).established ∧
    openGuard ({publicReview with publicity := [{publicity with
      knowledge := .checked 660 .no .no
      legacy := .unknown
    }]}.dispenses contractDeal) := by decide

theorem knowledge_at_conclusion_cannot_be_reused_as_publicity_for_pendency :
    (publicReview.publicEffect contractDeal).established ∧
    openGuard (publicReview.publicEffect lawsuit) ∧
    ({publicReview with publicity := [checkedJudgment]}.publicEffect lawsuit).established ∧
    openGuard ({publicReview with publicity := [{checkedJudgment with
      knowledge := .checked 680 .yes .no
    }]}.publicEffect lawsuit) := by decide

#print axioms emergency_authority_identifies_the_other_spouse_the_specific_obstruction_and_the_danger
#print axioms judicial_substitution_for_personal_affairs_is_not_the_emergency_power
#print axioms business_activity_covers_its_own_deal_and_operator_but_not_a_private_purchase
#print axioms tacit_permission_needs_knowledge_and_absence_of_internal_objection
#print axioms evidence_of_publicity_for_one_customer_does_not_answer_for_a_different_customer
#print axioms knowledge_at_conclusion_cannot_be_reused_as_publicity_for_pendency

private def foreignKnowledge : BusinessReview := {implicit with
  awareness := some {awareness with business := "Kenntnis eines ganz anderen Betriebs"}}
private def incompleteConsent : BusinessReview := {implicit with
  awareness := some {awareness with knowsTheOtherOperatesThisIndependentBusiness := .no}
  liveOrder := some {permitted with business := "Einwilligung zum Betrieb eines anderen Unternehmens"}
  approvalFileComplete := .unknown}

theorem unrelated_evidence_is_not_proof_against_permission_or_knowledge_of_this_business :
    openGuard foreignKnowledge.tacit ∧ openGuard (foreignKnowledge.dispenses contractDeal) ∧
    openGuard (incompleteConsent.dispenses contractDeal) ∧
    ({incompleteConsent with approvalFileComplete := .yes}.dispenses contractDeal).established false := by decide

#print axioms unrelated_evidence_is_not_proof_against_permission_or_knowledge_of_this_business

end GermanLegalLean.BGB.IndependentExceptionalCommunityManagement
