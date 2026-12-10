import GermanLegalLean.Statutes.BGB.CommunityJointIndividualPowers

namespace GermanLegalLean.BGB.IndependentJointIndividualPowers

open FamilySupport MarriageContracts MarriageContractCare MarriageContractEffects
open CommunityAssetHoldings CommunityAssetAdministration CommunitySoleManagement
open CommunityJointManagement CommunityJointIndividualPowers
open CommunitySpousesIndividualRights (PersonalMatter)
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
private def action (a : IndividualAffair) : IndividualReview := ⟨joint,couple.first,"Eingabebefugnis Q31",a,.yes⟩
private def mine : PersonalMatter := ⟨"Ausgeschlagene eigene Position V9",couple.first,.known 220,.yes⟩
private def their : PersonalMatter := ⟨"Nachlass des anderen E2",couple.second,.known 250,.yes⟩
private def estate : Classification := ⟨generalReview,
  ⟨couple,firstAgreement.contract.id,"Erbmasse C47",couple.second,"Unübertragbare gesonderte Rechtsposition",
    .later (.known 250) .yes,.yes,.no,.yes⟩,
  [],.yes⟩
private def easement : Classification := ⟨generalReview,
  ⟨couple,firstAgreement.contract.id,"Gemeinsames Nutzungsrecht H1",couple.first,"Dokumentiertes Gesamtgutsrecht",
    .initial .yes,.yes,.yes,.yes⟩,
  [],.yes⟩
private def danger : EmergencyParticipation := ⟨joint,couple.first,couple.second,
  .transaction "Schließen des Fluttors bei akutem Wassereintritt",.absence,.yes,.yes,.yes⟩
private def continued : ContinuedSuit := ⟨"Wasserrechtsstreit F90",couple.first,.known 156,.yes,.unknown⟩
private def lawsuit : ClaimedJointRight := ⟨easement,"Bauherrin der Nachbarschaft","Geltendmachung des Rechts O35",.yes⟩
private def oldDisposal : UnapprovedDisposition := ⟨{joint with community.reviewedAt := 410},
  "Verfügung J62",easement.asset.id,couple.second,couple.first,.known 410,.yes,.yes,.yes⟩

theorem emergency_in_joint_administration_has_two_distinct_legal_name_options :
    let proceeding : EmergencyParticipation := {danger with business := .lawsuit "Sofortiges Sicherungsverfahren bei Wasserzutritt"}
    danger.allowed.established ∧
    proceeding.allowed.established ∧
    supported danger.rules "alleinige-notverwaltung-im-eigenen-namen" ∧
    supported proceeding.rules "alleinige-notverwaltung-im-namen-beider-ehegatten" ∧
    ({danger with delayCreatesDanger := .no}.allowed).established false ∧
    ({danger with prevention := .neither}.allowed).established false ∧
    ({danger with impeded := couple.first}.allowed).established false := by decide

theorem personal_rights_and_inventory_have_different_ownership_conditions :
    (action (.succession .inheritance .renunciation mine)).allowed.established ∧
    (action (.succession .legacy .acceptance mine)).allowed.established ∧
    (action (.succession .inheritance .acceptance their)).allowed.established false ∧
    (action (.waiveCompulsoryShare mine)).allowed.established ∧
    (action (.waiveAccruedGains mine)).allowed.established ∧
    (action (.ownInventory mine)).allowed.established ∧
    (action (.otherInventory their (.notPrivate .yes))).allowed.established ∧
    (action (.otherInventory their (.assigned their.id estate .yes))).allowed.established false ∧
    openGuard (action (.otherInventory their .unknown)).allowed ∧
    (action (.rejectOffer mine)).allowed.established ∧
    (action (.rejectGift mine)).allowed.established ∧
    (action (.rejectOffer their)).allowed.established false := by decide

theorem the_other_spouse_the_same_pending_suit_and_a_third_party_require_their_own_legal_grounds :
    let otherCase := action (.sueOther {lawsuit with defendant := couple.second})
    let delayed := {continued with pending := .known 165}
    let wrongAct : UnapprovedDisposition := {oldDisposal with right := "Anderes vermögensrechtliches Objekt"}
    (action (.transactWithOther couple.second .yes)).allowed.established ∧
    (action (.transactWithOther lawsuit.defendant .yes)).allowed.established false ∧
    otherCase.allowed.established ∧
    (action (.sueOther lawsuit)).allowed.established false ∧
    (action (.continueSuit continued)).allowed.established ∧
    (action (.continueSuit {continued with pending := .known 166})).allowed.established false ∧
    openGuard (action (.continueSuit delayed)).allowed ∧
    (action (.continueSuit {delayed with alreadyPendingAtBeginningWithinSameTick := .yes})).allowed.established ∧
    (action (.sueThird lawsuit oldDisposal)).allowed.established ∧
    openGuard (action (.sueThird lawsuit {oldDisposal with noEffectiveApprovalThroughReview := .unknown})).allowed ∧
    (action (.sueThird lawsuit {oldDisposal with noEffectiveApprovalThroughReview := .no})).allowed.established false ∧
    (action (.sueThird lawsuit wrongAct)).allowed.established false := by decide

theorem the_enforcement_objection_and_emergency_conservation_do_not_replace_each_others_grounds :
    (action (.opposeEnforcement "Zwangsvollstreckung D17" .yes .yes)).allowed.established ∧
    openGuard (action (.opposeEnforcement "Zwangsvollstreckung D17" .yes .unknown)).allowed ∧
    (action (.opposeEnforcement "Fremdvollstreckung S74" .no .yes)).allowed.established false ∧
    (action (.conserve "Notabdichtung des gemeinsamen Vorratsraums" .yes .yes)).allowed.established ∧
    (action (.conserve "Reparatur ohne absehbare Folgen des Aufschubs" .yes .no)).allowed.established false ∧
    openGuard (action (.conserve "Ungeklärter Zusammenhang" .unknown .yes)).allowed := by decide

#print axioms emergency_in_joint_administration_has_two_distinct_legal_name_options
#print axioms personal_rights_and_inventory_have_different_ownership_conditions
#print axioms the_other_spouse_the_same_pending_suit_and_a_third_party_require_their_own_legal_grounds
#print axioms the_enforcement_objection_and_emergency_conservation_do_not_replace_each_others_grounds

end GermanLegalLean.BGB.IndependentJointIndividualPowers
