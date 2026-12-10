import GermanLegalLean.Statutes.BGB.ContinuedCommunityLiability

namespace GermanLegalLean.Verification.IndependentContinuationLiability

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
open ContinuedCommunityLiability
open CommunityLiquidationBalances (DebtKey)

private def priorDebt : DebtKey := ⟨"Werklohn Anspruch W11",spouses.first,"Susanne Kunz"⟩
private def newDebt : DebtKey := ⟨"Lagerraummiete M28",spouses.second,"Uwe Thoma"⟩
private def intoPool : CommunityJointLiability.PoolReview :=
  ⟨⟨joint 335,priorDebt.id,priorDebt.debtor,priorDebt.creditor,.yes⟩,.single (.other "Deliktischer Ersatzanspruch" .yes)⟩
private def estateDebt : ContinuedDebtReview := ⟨continuing,priorDebt,.ofDeceased (.joint intoPool) .yes,.yes⟩
private def independentlyOwed : ContinuedDebtReview := ⟨continuing,newDebt,.ofSurvivor "Bestehende eigene Miete" .yes,.yes⟩
private def land : InitialMember := ⟨"Eigentum an der Parzelle 5/2","Grundbuchblatt U38",.known 200,.yes⟩
private def future : InitialMember := ⟨"Eigentum Lösemittel-Fass", "Entstehung erst später",.known 384,.yes⟩
private def initial : OpeningPool := ⟨continuing.continuedPool,369,[land,future],.yes⟩
private def survivorClaim : SurvivorLiabilityReview :=
  ⟨estateDebt,spouses.second,.causedOnlyByEntry priorDebt 369 .yes,initial⟩
private def ownBasis : SurvivorLiabilityReview :=
  ⟨independentlyOwed,spouses.second,.simultaneousIndependentGround newDebt "Bestehende eigene Miete" .yes,initial⟩
private def initiallyAllocated (r : SurvivorLiabilityReview) (item : String) : Bool :=
  (r.rules item).any (fun b => b.id == "konkreter-gegenstand-im-anfangsbestand-der-vergleichbaren-haftungsmasse" && b.supported)

theorem section_1488_continues_a_previous_pool_debt_of_the_deceased_and_obligations_of_the_survivor :
    intoPool.recoverable.established ∧ (estateDebt.poolDebt).established ∧ independentlyOwed.poolDebt.established ∧
    ({estateDebt with origin := .ofDeceased (.separatelyEstablished priorDebt contract.id 335 .no) .yes}.poolDebt).established false ∧
    openIssue ({estateDebt with origin := .ofDeceased (.joint {intoPool with debt.creditor := newDebt.creditor}) .yes}.poolDebt) ∧
    ({estateDebt with origin := .ofDeceased (.separatelyEstablished priorDebt contract.id 375 .yes) .yes}.poolDebt).established false ∧
    ({independentlyOwed with debt.debtor := spouses.first}.poolDebt).established false := by decide

theorem personal_liability_and_the_narrow_part_requiring_the_analogy_are_separate :
    survivorClaim.personal.established ∧ survivorClaim.onlyBecauseOfEntry.established ∧
    ownBasis.personal.established ∧ (ownBasis.onlyBecauseOfEntry).established false ∧
    ({survivorClaim with survivor := common.person}.personal).established false ∧
    openIssue ({survivorClaim with basis := .causedOnlyByEntry newDebt 369 .yes}.onlyBecauseOfEntry) ∧
    openIssue ({ownBasis with basis := .causedOnlyByEntry newDebt 369 .yes}.onlyBecauseOfEntry) ∧
    hasDispute ({ownBasis with basis := .causedOnlyByEntry newDebt 369 .yes}.onlyBecauseOfEntry) := by decide

theorem the_constructed_historical_mass_uses_initial_debt_and_asset_identity_and_never_treats_new_assets_as_initial :
    initiallyAllocated survivorClaim land.item ∧
    (initial.hasItem continuing future.item).established false ∧
    !initiallyAllocated survivorClaim future.item ∧
    (initial.hasItem continuing "Nicht in der vollständigen Liste").established false ∧
    openIssue ({initial with listingOfInitialPoolIsComplete := .unknown}.hasItem continuing "Nicht in der unvollständigen Liste") ∧
    openIssue ({initial with fixedAt := 370}.hasItem continuing land.item) ∧ !initiallyAllocated ownBasis land.item := by decide

theorem the_claim_of_a_surviving_spouse_and_a_descendants_independent_duties_do_not_turn_the_descendant_into_a_personal_debtor :
    (estateDebt.descendantRule common.person).supported ∧
    (independentlyOwed.descendantRule common.person).supported ∧
    !(estateDebt.descendantRule onlyDecedent.person).supported ∧
    !(estateDebt.descendantRule spouses.second).supported := by decide

theorem an_identical_repeated_opening_row_is_accepted_but_conflicting_row_remains_disputed :
    let duplicate := {initial with assets := [land,future,land]}
    let conflict := {initial with assets := [land,future,{land with belongedToThisShareOfInitialPool := .no}]}
    (initial.hasItem continuing land.item).established ∧
    (duplicate.hasItem continuing land.item).established ∧ !hasDispute (duplicate.hasItem continuing land.item) ∧
    openIssue (conflict.hasItem continuing land.item) ∧ hasDispute (conflict.hasItem continuing land.item) := by decide

theorem a_post_termination_question_remains_separate_and_a_known_extinct_claim_cannot_support_it :
    let ended := {survivorClaim with liability.context.continuedPoolStillExistsAtAssessment := .no}
    let extinct := {ended with liability.obligationExistsInThisLegalContext := .no}
    survivorClaim.personal.established ∧ openIssue ended.personal ∧ extinct.personal.established false := by decide

theorem the_general_existence_result_does_not_pass_to_a_different_contested_title :
    let outside := {land with title := "Anderer rechtlich ausgeschlossener Anteil",belongedToThisShareOfInitialPool := .no}
    let opening := {initial with assets := [land,outside]}
    (opening.hasExactTitle continuing land.item outside.title).established false ∧
    (opening.hasExactTitle continuing land.item land.title).established ∧
    initiallyAllocated {survivorClaim with opening} land.item ∧
    ({survivorClaim with opening}.titleRule land.item land.title).supported ∧
    !({survivorClaim with opening}.titleRule land.item outside.title).supported ∧
    !(survivorClaim.titleRule future.item future.title).supported := by decide

#print axioms section_1488_continues_a_previous_pool_debt_of_the_deceased_and_obligations_of_the_survivor
#print axioms personal_liability_and_the_narrow_part_requiring_the_analogy_are_separate
#print axioms the_constructed_historical_mass_uses_initial_debt_and_asset_identity_and_never_treats_new_assets_as_initial
#print axioms the_claim_of_a_surviving_spouse_and_a_descendants_independent_duties_do_not_turn_the_descendant_into_a_personal_debtor
#print axioms an_identical_repeated_opening_row_is_accepted_but_conflicting_row_remains_disputed

#print axioms a_post_termination_question_remains_separate_and_a_known_extinct_claim_cannot_support_it
#print axioms the_general_existence_result_does_not_pass_to_a_different_contested_title

end GermanLegalLean.Verification.IndependentContinuationLiability
