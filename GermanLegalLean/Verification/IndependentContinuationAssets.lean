import GermanLegalLean.Statutes.BGB.ContinuedCommunityAssets

namespace GermanLegalLean.Verification.IndependentContinuationAssets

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

open ContinuedCommunityRefusal
open InheritanceAcceptance (NominalPeriod)

private def timeFrame : CalendarLimit := ⟨381,413,.sixWeeks,.yes,.no,none,.unknown⟩
private def timeEvidence : RefusalClock :=
  ⟨contract.id,spouses.second,.known 373,.known 381,.no,.no,some 381,none,.yes,timeFrame⟩
open ContinuedCommunityAssets

private def refusal : RefusalReview := ⟨reviewedWithLaw,timeEvidence,.none .yes,.none .yes⟩
private def continuing : ActiveContinuation := ⟨refusal,.none .yes,"Fortgesetzte Masse V18",.yes⟩
private def boat : CommunityAssetHoldings.Asset :=
  ⟨spouses,contract.id,"Boot Skagen 8","Viola Stenzel","Volles Eigentum",.initial .yes,.yes,.yes,.yes⟩
private def formerClassification : Classification := ⟨priorCommunity,boat,[],.yes⟩
private def award : OutsiderAward := ⟨boat.id,lost.estateId,onlyDecedent.person,.known 369,.yes,.yes⟩
private def review : AssetReview :=
  ⟨continuing,boat.id,boat.title,spouses.second,.formerPool formerClassification .yes (.none .yes),.none .yes,.none .yes,.yes,.unknown⟩
private def awarded (evidence : OutsiderAwardFile) : AssetReview :=
  {review with origin := .formerPool formerClassification .yes evidence}
private def existingBranch (r : AssetReview) (id : String) : Option (Branch String) := r.rules.find? (·.id == id)
private def commonTitle (r : AssetReview) : Option (Branch String) :=
  existingBranch r "gegenstand-ohne-zusaetzliche-rechtsgeschaeftliche-uebertragung-gemeinschaftlich"
private def titleSupport (r : AssetReview) : Bool := (commonTitle r).any (·.supported)
private def titleStart (r : AssetReview) : Option Tick := (commonTitle r).bind (·.eventAt)
private def outsideTitle (r : AssetReview) : Bool :=
  (existingBranch r "zugeordneter-gegenstand-faellt-dem-anderen-abkoemmling-zu").any (·.supported)
private def newAsset : AssetReview :=
  {review with item := "Werkzeugkoffer Z99",title := "Vollrecht Z99",origin := .laterForSurvivor (.known 399) .yes .no}
private def estateTitle : AssetReview :=
  {review with item := "Auto N 801",title := "Erworbener Titel H7",origin := .inheritedBySurvivor lost.estateId (.known 369) .yes}
private def child'sAsset : AssetReview :=
  {review with item := "Eigenes Vermögen des Kindes",person := common.person,origin := .childOwnsAtEntry .yes}
private def unrelated : ContinuedRegistryCorrection :=
  ⟨continuing.continuedPool,boat.id,"Eigentum am eingetragenen Schiff Skagen",common.person,spouses.second,.vessel .yes,.yes,.yes⟩

private def coherentTestamentary : TransferReservation :=
  ⟨estateTitle.item,spouses.second,spouses.first,.known 369,.testamentary "Letzter Wille V5" .yes⟩
private def linkedSuccessor (basis : SuccessorGround) : ReservedSuccessor :=
  ⟨newAsset.item,⟨spouses,contract.id,spouses.second,"Tatsächliches altes Vorbehaltsgut C2",360,.yes⟩,
    .known 360,.known 399,basis,.yes⟩

theorem former_pool_and_scoped_exclusion_require_the_same_actual_portion_and_its_file :
    review.common.established ∧ titleSupport review ∧ titleStart review = some 369 ∧
    (awarded (.awarded award)).common.established false ∧ outsideTitle (awarded (.awarded award)) ∧
    openIssue (awarded (.awarded {award with item := "Anderes Boot"})).common ∧
    openIssue (awarded .unknown).common ∧
    (awarded (.awarded {award with descendant := common.person})).common.established := by decide

theorem the_survivor_and_the_common_child_have_separate_acquisition_routes :
    newAsset.common.established ∧ titleStart newAsset = some 399 ∧
    estateTitle.common.established ∧ titleStart estateTitle = some 369 ∧
    ({newAsset with origin := .laterForSurvivor (.known 360) .yes .yes}.common).established false ∧
    openIssue ({newAsset with origin := .laterForSurvivor (.known 369) .yes .unknown}.common) ∧
    child'sAsset.childPrivate.established ∧ child'sAsset.common.established false ∧
    ({child'sAsset with person := onlyDecedent.person}.childPrivate).established false ∧
    ({child'sAsset with origin := .childAcquiresLater (.known 401) .yes .unknown}.childPrivate).established := by decide

theorem the_register_requires_the_exact_right_distinct_roles_and_legal_eligibility :
    (unrelated.applies review).established ∧
    ({unrelated with register := .land .no .yes}.applies review).established ∧
    ({unrelated with register := .vesselUnderConstruction .yes}.applies review).established ∧
    ({unrelated with object := "Andere Registernummer"}.applies review).established false ∧
    ({unrelated with register := .vessel .no}.applies review).established false ∧
    openIssue ({unrelated with exactlyTheRightThatBecameCommon := .unknown}.applies review) ∧
    ({unrelated with requester := onlyDecedent.person}.applies review).established false := by decide

theorem precisely_affirmed_reservation_and_intransferability_remove_the_survivors_later_acquisition :
    ({estateTitle with reservations := .testamentOrGift coherentTestamentary estateTitle.title .yes}.reserved).established ∧
    ({estateTitle with reservations := .testamentOrGift coherentTestamentary estateTitle.title .yes}.common).established false ∧
    ({newAsset with specialTreatment := .later .no}.special).established ∧
    ({newAsset with specialTreatment := .later .no}.common).established false ∧
    openIssue ({newAsset with specialTreatment := .later .unknown}.common) ∧
    (let wrongParty := {coherentTestamentary with acquiredBy := common.person};
      openIssue ({estateTitle with reservations := .testamentOrGift wrongParty estateTitle.title .yes}.reserved)) := by decide

theorem the_five_statutory_routes_preserve_real_predecesor_and_cause_identity :
    ([SuccessorGround.exercisingAnExistingRight,.replacementForDestruction,.replacementForDamage,.replacementForDeprivation,
      .legalTransactionRelatingToOriginal].all (fun base =>
        ({newAsset with reservations := .successor (linkedSuccessor base) .yes}.reserved).established)) ∧
    (let specialOrigin := linkedSuccessor .replacementForDamage
     openIssue ({newAsset with reservations := .successor specialOrigin .unknown}.reserved) ∧
     openIssue ({newAsset with reservations := .successor {specialOrigin with predecessor.communityContract := "Fremder Ehevertrag"} .yes}.reserved) ∧
     ({newAsset with reservations := .successor {specialOrigin with predecessor.atRelevantTime := 359} .yes}.reserved).established false) := by decide

theorem an_actual_acquisition_at_entry_or_later_survives_as_history_after_exit :
    titleSupport review ∧ titleStart review = some 369 ∧
    ({review with stillHeldWithThisTitle := .no}.common).established false ∧
    titleSupport {review with stillHeldWithThisTitle := .no} ∧
    titleStart {review with stillHeldWithThisTitle := .no} = some 369 ∧
    openIssue ({newAsset with context.continuedPoolStillExistsAtAssessment := .no}.becameCommon) ∧
    ({newAsset with context.continuedPoolStillExistsAtAssessment := .no,sameContinuedPoolStillExistedAtAcquisition := .yes}.becameCommon).established ∧
    ({newAsset with context.continuedPoolStillExistsAtAssessment := .no,sameContinuedPoolStillExistedAtAcquisition := .no}.becameCommon).established false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem a_same_day_testamentary_declaration_about_another_decedent_or_title_is_not_a_valid_exclusion :
    (let a := {estateTitle with reservations := .testamentOrGift {coherentTestamentary with transferor := "Unbeteiligte Erblasserin"} estateTitle.title .yes};
      a.survivorOrigin.established ∧ openIssue a.reserved ∧ openIssue a.common) ∧
    openIssue ({estateTitle with reservations := .testamentOrGift coherentTestamentary "Fremdes Recht" .yes}.reserved) ∧
    openIssue ({estateTitle with reservations := .testamentOrGift coherentTestamentary estateTitle.title .unknown}.reserved) := by decide

theorem a_later_acquisition_still_needs_the_actual_pool_to_exist_within_the_same_tick :
    let afterEnd := {newAsset with
      context.continuedPoolStillExistsAtAssessment := .no
      origin := .laterForSurvivor (.known 369) .yes .yes
      sameContinuedPoolStillExistedAtAcquisition := .no}
    afterEnd.survivorOrigin.established ∧ afterEnd.becameCommon.established false ∧ (titleStart afterEnd).isNone ∧
    openIssue ({afterEnd with sameContinuedPoolStillExistedAtAcquisition := .unknown}.becameCommon) ∧
    ({afterEnd with sameContinuedPoolStillExistedAtAcquisition := .yes}.becameCommon).established ∧
    hasDispute ({afterEnd with context.continuedPoolStillExistsAtAssessment := .yes}.becameCommon) ∧
    (titleStart estateTitle == some 369) := by decide

#print axioms former_pool_and_scoped_exclusion_require_the_same_actual_portion_and_its_file
#print axioms the_survivor_and_the_common_child_have_separate_acquisition_routes
#print axioms the_register_requires_the_exact_right_distinct_roles_and_legal_eligibility
#print axioms precisely_affirmed_reservation_and_intransferability_remove_the_survivors_later_acquisition
#print axioms the_five_statutory_routes_preserve_real_predecesor_and_cause_identity
#print axioms an_actual_acquisition_at_entry_or_later_survives_as_history_after_exit
#print axioms a_same_day_testamentary_declaration_about_another_decedent_or_title_is_not_a_valid_exclusion
#print axioms a_later_acquisition_still_needs_the_actual_pool_to_exist_within_the_same_tick

end GermanLegalLean.Verification.IndependentContinuationAssets
