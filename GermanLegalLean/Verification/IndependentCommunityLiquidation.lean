import GermanLegalLean.Statutes.BGB.CommunityLiquidation

namespace GermanLegalLean.Verification.IndependentCommunityLiquidation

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
private def beforeEnd : SettlementContext := {settlement with review.reviewedAt := 360,review.sameCommunityContinuesAtReview := .yes}
private def formerSole : PreviousArrangement := ⟨priorCommunity,.sole spouses.first "Damals geltende Alleinverwaltung" .yes,.yes⟩
private def formerJoint : PreviousArrangement := ⟨priorCommunity,.joint "Damals geltende Gemeinschaftsverwaltung" .yes,.yes⟩
private def activity := "Konkretes Verwaltungsgeschäft P6"
private def cooperator := "Drittperson Vera Koch"
private def actorNotInformed : EndAwareness := ⟨contract.id,activity,spouses.first,415,.no,.no⟩
private def thirdNotInformed : EndAwareness := ⟨contract.id,activity,cooperator,415,.no,.no⟩
private def temporary : TemporaryReview := ⟨settlement,activity,spouses.first,formerSole,some actorNotInformed,.yes,.yes⟩
private def reliance : ThirdReliance := ⟨temporary,cooperator,.known 415,some thirdNotInformed,.yes,.unknown⟩
private def preserveEstate : NecessaryMeasure :=
  ⟨settlement,"Übernahme einer notwendigen Betriebssicherung",spouses.first,spouses.second,.yes,.yes⟩
private def estateName := "Bevollmächtigte des Nachlasses Renate Schulte"
private def deathContext : SettlementContext :=
  {settlement with parties := .survivorAndEstate spouses.first spouses.second estateName .yes}
private def urgent : AfterDeathReview :=
  ⟨deathContext,spouses.second,spouses.first,.known 369,"Unverzüglich nötige Sicherung des Dachstuhls",
   formerJoint,.noneCanActYet 415 .yes,.yes,.yes,.yes⟩
private def isOpen (g : Guard) : Bool := !g.established && !g.established false
private def hasDispute (g : Guard) : Bool := g.premises.any (·.evidence == .disputed)

theorem settlement_after_end_and_1419_restriction_track_the_same_undivided_pool :
    settlement.settlementObligation.established ∧ settlement.jointAdministration.established ∧
    (pastEnd.rule settlement.review).supported ∧
    ({settlement with undivided.unpartitionedPoolStillExists := .no}.jointAdministration).established false ∧
    !({pastEnd with unpartitionedPoolStillExists := .no}.rule settlement.review).supported ∧
    isOpen ({settlement with undivided.unpartitionedPoolStillExists := .unknown}.jointAdministration) := by decide

/-- Eine bis zur Vergangenheit bestehende und erst später endende Gütergemeinschaft ist kein Eingabeproblem. -/
theorem a_known_later_termination_is_consistent_with_continued_earlier_community :
    beforeEnd.settlementObligation.established false ∧ !hasDispute beforeEnd.settlementObligation ∧
    hasDispute ({settlement with review.sameCommunityContinuesAtReview := .yes}.settlementObligation) := by decide

theorem former_authority_last_until_actual_or_constructive_knowledge_by_that_spouse :
    temporary.mayContinue.established ∧
    ({temporary with awareness := some {actorNotInformed with legallyShouldHaveKnown := .yes}}.mayContinue).established false ∧
    ({temporary with awareness := some {actorNotInformed with knewOfTermination := .yes}}.mayContinue).established false ∧
    isOpen ({temporary with awareness := some {actorNotInformed with atTime := 430}}.mayContinue) ∧
    ({temporary with exactActWithinEarlierPowersOfThisSpouse := .no}.mayContinue).established false := by decide

theorem third_partys_knowledge_is_distinct_from_the_spouses_actual_former_power :
    reliance.canInvoke.established ∧
    ({reliance with awareness := some {thirdNotInformed with knewOfTermination := .yes}}.excluded).established ∧
    ({reliance with awareness := some {thirdNotInformed with legallyShouldHaveKnown := .yes}}.canInvoke).established false ∧
    isOpen ({reliance with temporary.awareness := some {actorNotInformed with knewOfTermination := .yes}}.canInvoke) ∧
    ({reliance with temporary.awareness := some {actorNotInformed with knewOfTermination := .yes},protectionDespiteLossOfActualPriorPower := .yes}.canInvoke).established ∧
    isOpen ({reliance with awareness := some {thirdNotInformed with observer := "Gleichnamiger anderer Beteiligter"}}.canInvoke) := by decide

theorem a_needed_conservation_measure_can_be_taken_alone_without_a_proved_cooperation_duty :
    preserveEstate.cooperationDuty.established ∧ preserveEstate.mayConserveAlone.established ∧
    ({preserveEstate with neededToConserveTheUndividedPool := .no}.mayConserveAlone).established false ∧
    isOpen ({preserveEstate with requiredForProperAdministration := .unknown}.cooperationDuty) ∧
    ({preserveEstate with requiredForProperAdministration := .unknown}.mayConserveAlone).established := by decide

theorem emergency_duty_lasts_until_a_qualified_heir_can_act_and_excludes_former_deceased_sole_manager :
    urgent.survivorMustAct.established ∧
    ({urgent with heirCare := .firstAbleSince "Erbe V87" (.known 409) .yes}.survivorMustAct).established false ∧
    ({urgent with heirCare := .firstAbleSince "Erbe V87" (.known 419) .yes}.survivorMustAct).established ∧
    ({urgent with delayCausesDanger := .no}.survivorMustAct).established false ∧
    isOpen ({urgent with heirCare := .firstAbleSince "Unbestätigter Erbe" (.known 409) .no}.survivorMustAct) ∧
    ({urgent with prior.mode := .sole spouses.second "Verstorbener war Alleinverwalter" .yes}.survivorExcused).established := by decide

/-- Bei zwei positiven, einander ausschließenden Rollenbelegen darf keine persönliche Übergangspflicht folgen. -/
theorem survivor_duty_is_open_if_roles_conflict_and_independent_of_known_estate_representative :
    let conflicts := {urgent with deceased := spouses.first,survivor := spouses.second}
    urgent.survivorMustAct.established ∧
    isOpen conflicts.survivorMustAct ∧ hasDispute conflicts.survivorMustAct ∧
    ({urgent with settlement.parties := .survivorAndEstate spouses.first spouses.second "" .unknown}.survivorMustAct).established := by decide

#print axioms settlement_after_end_and_1419_restriction_track_the_same_undivided_pool
#print axioms a_known_later_termination_is_consistent_with_continued_earlier_community
#print axioms former_authority_last_until_actual_or_constructive_knowledge_by_that_spouse
#print axioms third_partys_knowledge_is_distinct_from_the_spouses_actual_former_power
#print axioms a_needed_conservation_measure_can_be_taken_alone_without_a_proved_cooperation_duty
#print axioms emergency_duty_lasts_until_a_qualified_heir_can_act_and_excludes_former_deceased_sole_manager
#print axioms survivor_duty_is_open_if_roles_conflict_and_independent_of_known_estate_representative

end GermanLegalLean.Verification.IndependentCommunityLiquidation
