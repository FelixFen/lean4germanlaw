import GermanLegalLean.Verification.IndependentInheritanceChallenge
import GermanLegalLean.Statutes.BGB.InheritanceContractPriority

namespace GermanLegalLean.Verification.IndependentInheritancePriority
open GermanLegalLean GermanLegalLean.BGB
open GermanLegalLean.Verification.IndependentInheritanceChallenge (baseline date ticks testator counterparty occurrence opened disputed)
open InheritanceContractPriority
open InheritanceAcceptance (Observed)
open PerformanceBreach (Occurrence)

private def m := baseline.matter
private def estate := "Konkreter Nachlass des Erblassers aus Urkunde EC41"
private def beneficiary := "Vertragsmäßig bedachter pflichtteilsberechtigter Abkömmling K12"
private def scope := "Alleinberechtigung an der ausdrücklich bezeichneten ersten Erbposition"
private def protectedRight : ContractualRight :=
  ⟨m.agreement,{m.disposition with kind := .heirAppointment,clause := "Vertragliche Stellung Z2"},
    beneficiary,estate,scope,.yes⟩
private def testament (name : String) (stamp : Tick) : OtherDisposition :=
  let record : TestamentaryDesignations.Evaluation := ⟨m.agreement.document.caseId,"Vergleich konkreter Verfügungen",m.asOf,.yes⟩
  let instrument : TestamentaryDesignations.Will := ⟨record,name,testator,Observed.at stamp⟩
  ⟨instrument,"Klausel 2",name ++ " · Erklärung",.testament .yes,estate,scope,
    some "Anderer Kandidat aus tatsächlich unvereinbarer Erbposition Z7",.yes⟩
private def older : Comparison :=
  ⟨protectedRight,testament "T18 · früheres Testament" (ticks (date 2024 3 23)),.exclusiveHeirInSamePosition .yes⟩
private def revised : Comparison :=
  ⟨protectedRight,testament "T39 · späteres Testament" (ticks (date 2027 4 7)),.exclusiveHeirInSamePosition .yes⟩
private def defaults : LaterReview := ⟨revised,.excludedAfterReview,.excludedAfterReview,none⟩
private def permittedWithdrawal : ReservedWithdrawal :=
  ⟨m.agreement.document.id,protectedRight.disposition.clause,revised.other.will.id,revised.other.clause,
    revised.other.eventId,"Geprüftes Rücktrittsrecht gerade für Z2",counterparty,
    occurrence "Tod des anderen Vertragspartners für diese Ausübung vor Testament" (ticks (date 2027 2 27)),.yes,
    scope,ticks (date 2027 4 7),m.agreement.document.caseId⟩
private def protectedScope : ProtectiveScope :=
  ⟨m.agreement.document.caseId,revised.other.will.id,revised.other.eventId,ticks (date 2027 4 7),scope⟩
private def protectedControl : ProtectiveOrder :=
  ⟨m.agreement.document.id,protectedRight.disposition.clause,revised.other.clause,beneficiary,.yes,
    .overIndebted .yes,.lifetimeAdministration "Vom Erblasser eingesetzte Testamentsvollstreckerin" .yes,.yes,protectedScope⟩
private def recordedDeath : EffectAtOpening :=
  ⟨protectedControl.order,beneficiary,testator,occurrence "Tatsächlicher Erbfall E48" (ticks (date 2028 5 30)),.overIndebtedness .yes,protectedScope⟩
private def withProtection : LaterReview :=
  ⟨{revised with impairment := .legallyAssessed .yes},.excludedAfterReview,.documented protectedControl,some recordedDeath⟩

set_option maxRecDepth 23000
set_option maxHeartbeats 46000000

theorem the_opposed_dispositions_require_both_the_same_interest_and_the_right_temporal_order :
    let simultaneous := {revised with other.will.executed := Observed.at m.agreement.document.concluded.atTime}
    older.hasEarlierWill.established && older.laterCandidate.established false &&
    revised.hasEarlierWill.established false && defaults.ineffective.established &&
    ({older with other.extentToCompare := "Andere Vertragsposition"}.hasEarlierWill).established false &&
    ({revised with other.will.testator := "Andere Erblasserin A12"}.laterCandidate).established false &&
    ({older with impairment := .legallyAssessed .no}.hasEarlierWill).established false &&
    opened simultaneous.hasEarlierWill && opened simultaneous.laterCandidate :=
  by decide +kernel

theorem a_fully_matched_withdrawal_can_be_substantive_but_a_different_act_or_later_death_cannot_support_it :
    let withdrawal := {defaults with reservedWithdrawal := .documented permittedWithdrawal}
    let fromAnotherDeed := {withdrawal with comparison.other.will.id := "Andere rechtliche Urkunde"}
    let deathTooLate := {permittedWithdrawal with actualDeath.atTime := ticks (date 2027 8 5)}
    withdrawal.withdrawalException.established && withdrawal.ineffective.established false &&
    opened fromAnotherDeed.withdrawalException &&
    ({defaults with reservedWithdrawal := .documented deathTooLate}.withdrawalException).established false &&
    opened ({defaults with reservedWithdrawal := .unknown}.ineffective) :=
  by decide +kernel

theorem disappearance_of_the_legal_protection_ground_changes_the_succession_result_without_changing_the_historical_order :
    let removedDebt := {recordedDeath with state := .overIndebtedness .no}
    let afterImprovement := {withProtection with protectionAtOpening := some removedDebt}
    let unknownAtDeath := {withProtection with protectionAtOpening := some {recordedDeath with state := .overIndebtedness .unknown}}
    let wronglyMatched := {withProtection with protectionAtOpening := some {recordedDeath with descendant := "Anderer Abkömmling"}}
    withProtection.protectionException.established && withProtection.protectionEffect.established &&
    afterImprovement.protectionException.established && afterImprovement.protectionEffect.established false &&
    opened unknownAtDeath.protectionEffect && wronglyMatched.protectionEffect.established false :=
  by decide +kernel

theorem a_scope_limited_withdrawal_cannot_be_reused_for_a_separate_extent_of_the_same_clause :
    let carried : LaterReview := { defaults with reservedWithdrawal := .documented permittedWithdrawal }
    let independentExtent := "Rechtlich selbständige andere Erbschaftsposition derselben Klausel"
    let misallocated : LaterReview := {
      carried with
      comparison.right.extent := independentExtent
      comparison.other.extentToCompare := independentExtent }
    carried.comparison.right.extent ≠ misallocated.comparison.right.extent ∧
    carried.withdrawalException.established ∧ opened misallocated.withdrawalException :=
  by decide +kernel

theorem a_protective_assessment_and_its_effect_cannot_be_reused_in_another_deed_with_the_same_clause_name :
    let otherDeed := testament "T59 · eigenständiges späteres Testament" (ticks (date 2028 1 14))
    let transferred : LaterReview := {withProtection with comparison.other := otherDeed}
    withProtection.comparison.other.will.id ≠ transferred.comparison.other.will.id ∧
    withProtection.comparison.other.will.executed.time ≠ transferred.comparison.other.will.executed.time ∧
    opened transferred.protectionException ∧ !transferred.protectionEffect.established :=
  by decide +kernel

theorem a_positively_documented_death_before_personal_execution_leaves_the_related_order_disputed :
    let earlierDeath := {recordedDeath with death.atTime := ticks (date 2027 3 24)}
    let afterDeath := {withProtection with protectionAtOpening := some earlierDeath}
    earlierDeath.death.atTime < (afterDeath.comparison.other.will.executed.time.getD 0) ∧
    disputed afterDeath.protectionException ∧ opened afterDeath.protectionException ∧
    disputed afterDeath.protectionEffect ∧ opened afterDeath.protectionEffect :=
  by decide +kernel

#print axioms the_opposed_dispositions_require_both_the_same_interest_and_the_right_temporal_order
#print axioms a_fully_matched_withdrawal_can_be_substantive_but_a_different_act_or_later_death_cannot_support_it
#print axioms disappearance_of_the_legal_protection_ground_changes_the_succession_result_without_changing_the_historical_order
#print axioms a_scope_limited_withdrawal_cannot_be_reused_for_a_separate_extent_of_the_same_clause
#print axioms a_protective_assessment_and_its_effect_cannot_be_reused_in_another_deed_with_the_same_clause_name
#print axioms a_positively_documented_death_before_personal_execution_leaves_the_related_order_disputed

end GermanLegalLean.Verification.IndependentInheritancePriority
