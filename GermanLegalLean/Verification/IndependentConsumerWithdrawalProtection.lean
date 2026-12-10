import GermanLegalLean.Statutes.BGB.ConsumerWithdrawalProtection

namespace GermanLegalLean.Independent.WithdrawalProtection

open GermanLegalLean.BGB
open ConsumerWithdrawalProtection
open ConsumerConstructionWithdrawal (NotarialFile NoticeFile)
open ConsumerConstructionCases (tick inText access)

private def context : ConsumerConstructionContracts.Context :=
  ⟨⟨"Projekt Nordzaun","Mira Kern","Hausbau Nehr GmbH",tick 8,.yes,.yes,.given .yes,.given .yes,.yes⟩,
    tick 21,⟨"Haus Nordzaun",.main .buildingOrStructure,.yes⟩,"Errichtung des Wohnhauses",
    .newBuilding .yes,.yes,.workOnly⟩
private def matter : Matter :=
  ⟨{contract := context.contract,asOf := context.asOf},"Kundenbindung NZ7",.constructionUnder650l,.yes⟩
private def exercised : Exercise := ⟨matter.ref,⟨"Widerruf NZ11",tick 11,.yes⟩,.yes⟩
private def charge : AdditionalClaim :=
  ⟨matter.ref,exercised.withdrawal.name,"Bearbeitungsentgelt 90 Euro",matter.ref.business,matter.ref.consumer,.yes,.yes⟩
private def provision : ProtectedProvision := ⟨matter.ref,"§ 355 Abs. 2 BGB",.yes,.no⟩
private def clause : Deviation := ⟨provision,⟨"Fristklausel NZ8",tick 8,.yes⟩,.yes,.yes⟩
private def diversion : Circumvention := ⟨provision,⟨"Ausgliederung des Buchungsvorgangs NZ8-B",tick 8,.yes⟩,.yes⟩
private def issue : EvidentiaryDispute :=
  ⟨matter.ref,"Fristbeginn der ersten ordnungsgemäßen Belehrung",.beginning,context.asOf,.yes⟩
private def noticeId := "Nachträgliche Belehrung NZ10"
private def notice : NoticeFile :=
  ⟨matter.ref.contract,noticeId,matter.ref.business,matter.ref.consumer,
    some (access noticeId matter.ref.consumer 10),inText,.model ⟨.yes,.yes⟩⟩
private def notarisation : NotarialFile :=
  ⟨matter.ref.contract,matter.ref.business,matter.ref.consumer,.conclusion context.contract.atTime,.no⟩
private def construction : ConstructionStart := ⟨issue,context,notarisation,some notice⟩
private def unresolved (g : Guard) := !(g.established || g.established false)

set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

theorem exclusion_requires_an_effective_scoped_withdrawal_and_a_charge_based_on_it :
    (charge.excluded exercised matter).established ∧
    (charge.excluded {exercised with legallyEffectiveExerciseOfThisRight := .no} matter).established false ∧
    ({charge with against := "Andere Kundin"}.excluded exercised matter).established false ∧
    ({charge with arisesBecauseOfThisWithdrawal := .no}.excluded exercised matter).established false ∧
    ({charge with beyondTheSubtitle := .no}.excluded exercised matter).established false ∧
    unresolved (charge.excluded {exercised with ref.contract := "Fremder Vertrag"} matter) := by decide

theorem uncertain_subtitle_coverage_neither_authorises_nor_excludes_the_surcharge :
    unresolved (charge.excluded exercised {matter with subtitleAppliesToThisRight := .unknown}) ∧
    unresolved ({charge with beyondTheSubtitle := .unknown}.excluded exercised matter) ∧
    unresolved ({charge with arisesBecauseOfThisWithdrawal := .disputed}.excluded exercised matter) := by decide

theorem statutory_exception_and_actual_disadvantage_are_separate_conditions :
    (clause.prohibited matter).established ∧
    ({clause with toTheConsumersDetriment := .no}.prohibited matter).established false ∧
    ({clause with provision.lawOtherwiseProvidesForThisIssue := .yes}.prohibited matter).established false ∧
    unresolved ({clause with provision.lawOtherwiseProvidesForThisIssue := .unknown}.prohibited matter) ∧
    ({clause with term.atTime := tick 29}.prohibited matter).established false := by decide

theorem actual_circumvention_keeps_only_the_identified_protection_applicable :
    (diversion.protectionContinues matter).established ∧
    ({diversion with avoidsTheProtectionOfThisRule := .no}.protectionContinues matter).established false ∧
    ({diversion with provision.lawOtherwiseProvidesForThisIssue := .yes}.protectionContinues matter).established false ∧
    unresolved ({diversion with provision.ref.coveredRight := .other "§ 495 Abs. 1 BGB"}.protectionContinues matter) := by decide

theorem the_burden_follows_the_actual_dispute_over_commencement_not_a_different_timing_question :
    (issue.burdenOnBusiness matter).established ∧
    ({issue with question := .duration}.burdenOnBusiness matter).established false ∧
    ({issue with question := .dispatch}.burdenOnBusiness matter).established false ∧
    ({issue with question := .longStop}.burdenOnBusiness matter).established false ∧
    ({issue with actuallyDisputed := .no}.burdenOnBusiness matter).established false ∧
    unresolved ({issue with actuallyDisputed := .unknown}.burdenOnBusiness matter) ∧
    unresolved ({issue with ref.declaration := "Erklärung des anderen Vorgangs"}.burdenOnBusiness matter) := by decide

theorem receipt_is_only_one_fact_and_the_notarial_exception_limits_the_applicable_right :
    (construction.burdenOnBuilder matter).established ∧
    (construction.deliveredNoticeEvidence matter).2 = some (tick 10) ∧
    ({construction with notice := none}.burdenOnBuilder matter).established ∧
    ({construction with notice := none}.deliveredNoticeEvidence matter).2 = none ∧
    ({construction with notarial.notarisation := .yes}.burdenOnBuilder matter).established false ∧
    ({construction with notarial.notarisation := .yes}.deliveredNoticeEvidence matter).2 = none ∧
    ({construction with notice := some {notice with communicationForm.readable := .no}}.deliveredNoticeEvidence matter).2 = none := by decide

#print axioms exclusion_requires_an_effective_scoped_withdrawal_and_a_charge_based_on_it
#print axioms uncertain_subtitle_coverage_neither_authorises_nor_excludes_the_surcharge
#print axioms statutory_exception_and_actual_disadvantage_are_separate_conditions
#print axioms actual_circumvention_keeps_only_the_identified_protection_applicable
#print axioms the_burden_follows_the_actual_dispute_over_commencement_not_a_different_timing_question
#print axioms receipt_is_only_one_fact_and_the_notarial_exception_limits_the_applicable_right

end GermanLegalLean.Independent.WithdrawalProtection
