import GermanLegalLean.Statutes.BGB.CommunityLiquidationAssets

namespace GermanLegalLean.Verification.IndependentCommunityLiquidationAssets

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
open CommunityLiquidationAssets
open AssignmentDebtorProtection (Transfer LaterAct FinalJudgment Filing)
open ClaimReleaseAndAssignment (ClaimFrame)
open PerformanceBreach (Occurrence)

private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def who := "Hanno Weiss"
private def priorAddress := "Händlerin Grita Wild"
private def rightName := "Vergütung für Werkzeug T22"
private def thirdPerson := "Neuer Einziehungsberechtigter Walter Starke"
private def originEvent := "Abwicklungsgeschäft Verwertung T22"
private def acquisition : Acquisition :=
  ⟨settlement,rightName,.receivable who,.known 386,.transaction originEvent (.known 384) .yes,.yes,.yes⟩
private def noKnowledge : DebtorKnowledge := .noneThrough rightName who 415 .yes
private def firstActualKnowledge (atTime : Tick) : DebtorKnowledge := .observed rightName who (.known atTime) .yes
private def roles : CreditorRoles := ⟨"Zuordnung Protokoll K92",priorAddress,"Viola und Sven zur gesamten Hand",.yes⟩
private def protection : DebtorProtection :=
  ⟨⟨acquisition,who,noKnowledge⟩,⟨⟨⟨rightName,originEvent,who,priorAddress⟩,.whole⟩,415,.yes,.yes⟩,roles⟩
private def attribution : Transfer := .byAttribution
  ⟨protection.claim,⟨protection.claim.portion,roles.transferId,priorAddress,roles.collectiveCreditorPosition⟩,
    ⟨rightName,386,.yes⟩,"§ 1473 Absatz 2 BGB",.yes⟩
private def payment : DebtorAction :=
  ⟨attribution.key,"Zahlung 15",who,priorAddress,.performance,⟨"Zahlung 15",398,.yes⟩,.yes,.yes,none,none⟩
private def assignmentAgain : LaterAct :=
  ⟨attribution.key,"Verfügung 19",thirdPerson,priorAddress,.secondAssignmentByFormer,
    ⟨"Verfügung 19",393,.yes⟩,.yes,.yes⟩
private def sumLawfullyOwed : SetOff.Position :=
  ⟨⟨⟨"Gegenforderung Q","Geld","Erstattung Q",priorAddress,who⟩,
     ⟨rightName,"Geld","Vergütung T22",who,priorAddress⟩⟩,
    412,.yes,.yes,.yes,.yes,.yes,.no,.no,.yes⟩
private def setOff : SetOffEvidence :=
  ⟨attribution.key,386,sumLawfullyOwed,⟨"Erwerb Q",378,.yes⟩,.yes,.found 408,.found 395,.unknown,.unknown,.yes,.yes⟩
private def writtenDeparture : SettlementAgreement :=
  ⟨"Einigung zur Überschussverteilung",contract.id,.known 402,[.divisionOfSurplus],.yes,.yes⟩
private def plan : SettlementPlan := ⟨settlement,.divisionOfSurplus,.identified writtenDeparture .yes⟩

theorem actual_mass_related_acquisition_and_informed_debtor_are_independent :
    acquisition.addsToPool.established ∧ protection.review.opposable.established false ∧
    ({protection.review with knowledge := firstActualKnowledge 404}.opposable).established ∧
    openIssue ({protection.review with knowledge := .observed "Andere Forderung" who (.known 404) .yes}.opposable) ∧
    ({acquisition with basis := .transaction originEvent (.known 384) .no}.addsToPool).established false ∧
    openIssue ({acquisition with actuallyAcquiredInLaw := .unknown}.addsToPool) := by decide

theorem time_and_identity_of_debtor_knowledge_control_paid_and_later_transferred_claims :
    (protection.actionProtected payment .unknown).established ∧
    ({protection with review.knowledge := firstActualKnowledge 394}.actionProtected payment .unknown).established false ∧
    ({protection with review.knowledge := firstActualKnowledge 406}.actionProtected payment .unknown).established ∧
    openIssue ({protection with review.knowledge := firstActualKnowledge 398}.actionProtected payment .unknown) ∧
    (protection.laterActionProtected assignmentAgain {payment with other := thirdPerson} .unknown).established ∧
    ({protection with review.knowledge := firstActualKnowledge 394}.laterActionProtected assignmentAgain
      {payment with other := thirdPerson} .unknown).established false ∧
    (protection.laterActionProtected {assignmentAgain with author := thirdPerson}
      {payment with other := thirdPerson} .unknown).established false := by decide

theorem the_two_exceptions_to_set_off_are_distinct :
    (protection.setOffProtected setOff .unknown).established ∧
    ({protection with review.knowledge := firstActualKnowledge 404}.setOffProtected setOff .unknown).established false ∧
    ({protection with review.knowledge := firstActualKnowledge 404}.setOffProtected
      {setOff with counterclaimMaturity := .found 402} .unknown).established ∧
    ({protection with review.knowledge := firstActualKnowledge 404}.setOffProtected
      {setOff with counterclaimAcquired := ⟨"Späterer Erwerb Q",405,.yes⟩,
                   counterclaimMaturity := .found 407,assignedClaimMaturity := .found 409} .unknown).established false := by decide

private def disputedProtection : DebtorProtection := {protection with review.knowledge := .disputed}
private def hasDispute (g : Guard) : Bool := g.gaps.any (·.evidence == .disputed)

theorem the_same_expressly_disputed_knowledge_remains_open_in_all_three_cross_references :
    hasDispute (disputedProtection.actionProtected payment .unknown) ∧
    hasDispute (disputedProtection.laterActionProtected assignmentAgain {payment with other := thirdPerson} .unknown) ∧
    hasDispute (disputedProtection.setOffProtected setOff .unknown) ∧
    openIssue (disputedProtection.actionProtected payment .unknown) ∧
    openIssue (disputedProtection.laterActionProtected assignmentAgain {payment with other := thirdPerson} .unknown) ∧
    openIssue (disputedProtection.setOffProtected setOff .unknown) := by decide

private def courtroomAct : DebtorAction :=
  ⟨attribution.key,"Prozess 87",who,priorAddress,.courtJudgment,⟨"Rechtshängigkeit 87",396,.yes⟩,.yes,.yes,
    some ⟨attribution.key,"Prozess 87","Teilzahlung anerkannt",⟨"Rechtskraft 87",411,.yes⟩,.yes,.yes⟩,
    some ⟨attribution.key,"Prozess 87",⟨"Eingang 87",391,.yes⟩,.yes⟩⟩

theorem the_known_judgment_requires_specific_proceedings_and_knowledge_at_pendency :
    ({protection with review.knowledge := firstActualKnowledge 403}.actionProtected courtroomAct .unknown).established ∧
    ({protection with review.knowledge := firstActualKnowledge 395}.actionProtected courtroomAct .unknown).established false ∧
    openIssue (protection.actionProtected {courtroomAct with filing := none} .unknown) ∧
    openIssue (protection.actionProtected {courtroomAct with judgment := none} .unknown) := by decide

private def massItem : ExistingAsset :=
  ⟨contract.id,"Lastwagen der Masse",380,.laterAcquisition (.known 375) "Ersatz im Rahmen der Abwicklung" .yes,.yes⟩
private def compensation : Acquisition :=
  ⟨settlement,"Versicherungsleistung",.asset,.known 386,.compensation massItem .damaged (.known 380) .yes,.yes,.yes⟩
private def exercisingRight : Acquisition :=
  ⟨settlement,"Aus bezogenem Recht",.asset,.known 386,.heldRight {massItem with legallyHeldAt := 386} .yes,.yes,.yes⟩

private def compensationOutside : Acquisition := {
  compensation with
  basis := .compensation {massItem with belongedImmediatelyBeforeRelevantEvent := .no} .damaged (.known 380) .yes
}

theorem actual_replacement_and_right_require_the_identified_item_to_belong_to_the_pool :
    compensation.addsToPool.established ∧ exercisingRight.addsToPool.established ∧
    compensationOutside.addsToPool.established false ∧
    ({exercisingRight with arisesExactlyFromThisBasis := .no}.addsToPool).established false :=
  by decide

private def ambiguousOtherIssue : SettlementPlan :=
  ⟨settlement,.paymentOfPoolLiabilities,.identified {writtenDeparture with coversListedAreasCompletely := .unknown} .unknown⟩

theorem settlement_departure_only_displaces_this_globally_classified_issue :
    plan.departure.established ∧ plan.statutoryProcedure.established false ∧
    ({plan with issue := .paymentOfPoolLiabilities}.statutoryProcedure).established ∧
    openIssue ambiguousOtherIssue.statutoryProcedure ∧
    openIssue ({plan with alternatives := .identified {writtenDeparture with community := "Fremde Masse"} .unknown}.statutoryProcedure) ∧
    ({plan with alternatives := .noDeparture .yes}.statutoryProcedure).established := by decide

#print axioms actual_mass_related_acquisition_and_informed_debtor_are_independent
#print axioms time_and_identity_of_debtor_knowledge_control_paid_and_later_transferred_claims
#print axioms the_two_exceptions_to_set_off_are_distinct
#print axioms the_same_expressly_disputed_knowledge_remains_open_in_all_three_cross_references
#print axioms the_known_judgment_requires_specific_proceedings_and_knowledge_at_pendency
#print axioms actual_replacement_and_right_require_the_identified_item_to_belong_to_the_pool
#print axioms settlement_departure_only_displaces_this_globally_classified_issue

end GermanLegalLean.Verification.IndependentCommunityLiquidationAssets
