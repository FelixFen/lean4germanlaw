import GermanLegalLean.Statutes.BGB.PostDivorceEmployment

namespace GermanLegalLean.Verification.IndependentPostDivorceEmployment

open GermanLegalLean.BGB

open PostDivorceCare
open MarriageImpediments (Key)

private def family : Key := ⟨"Ehe HW19", "Geschiedene Eheperson Beate Arndt", "Geschiedene Eheperson Tobias Umland"⟩
private def caseRecord : DivorceRequirements.Case := ⟨family,"Scheidungssache D71","Zuständiges Familiengericht",190,700,.unknown,.yes⟩
private def petition : DivorceRequirements.Petition := ⟨family,caseRecord.proceeding,"Antrag A38",family.first,.known 330,.yes,.yes⟩
private def ruling : DivorceRequirements.Decision := ⟨family,caseRecord.proceeding,caseRecord.familyCourt,petition.petition,
  "Scheidungsbeschluss GD7",.known 425,.known 470,.yes,.unknown,.unknown⟩
private def claim : ClaimKey := ⟨family,caseRecord.proceeding,family.first,family.second,"Exakt bezeichneter ungedeckter Teil U31"⟩
private def at530 : Review := ⟨claim,caseRecord,petition,ruling,530,.yes⟩
open PostDivorceEmployment

private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def task : Employment := ⟨claim,"Bezeichnete angemessene vertragliche Tätigkeit S48",530,⟨.yes,.yes,.yes,.yes,.yes⟩,⟨.yes,.yes,.no⟩⟩
private def oldTask := {task with assessedAt := 510}
private def eligibleForTraining := {task with factors.correspondsToTraining := .no, factors.correspondsToSkills := .no}
private def retraining : QualificationDuty := ⟨claim,530,.retraining,"Rechtlich erforderliche zusätzliche berufliche Qualifizierung LP69",
  eligibleForTraining,.yes,.yes,.yes,.yes⟩
private def noPrior : EarlierEntitlements := ⟨claim,530,.no,.no,.no⟩
private def employmentLost : WorkSearch := ⟨claim,530,.yes⟩
private def currentMoney : LegalAmounts := ⟨claim,530,.currentEmployment task.job,110000,70000,.yes,.yes⟩
private def currentDeficit : Shortfall := ⟨claim,530,.currentEmployment task.job,.yes,some currentMoney⟩
private def current : CurrentWorkIncome := ⟨task,.yes,currentDeficit⟩
private def currentReview : OrdinaryReview := ⟨noPrior,some employmentLost,some current⟩
private def otherSource := {currentMoney with basis := .currentEmployment "Anderer Arbeitgeber, anderer Ertrag"}
private def externalIncome := {currentReview with currentIncome := some {current with deficit.amounts := some otherSource}}
private def lostTraining : FormerClaimEnded := ⟨claim,"Früher tatsächlich zu gewährender Ausbildungsunterhalt TQ27",.training,.known 500,.yes,.yes⟩
private def oldIncome : LegalAmounts := ⟨claim,530,.sustainablySecured oldTask.job 510 520,110000,30000,.yes,.yes⟩
private def stillNeeded : Shortfall := ⟨claim,530,.sustainablySecured oldTask.job 510 520,.yes,some oldIncome⟩
private def history : HistoricalIncomeLoss := ⟨claim,oldTask,510,.known 520,.yes,.yes,.yes,.yes,.portion .yes stillNeeded,.yes,.unknown⟩
private def dispute (g : Guard) : Bool := g.gaps.any (·.evidence == Evidence.disputed)
private def boundOldMoney (quantity : LegalAmounts) := {history with sustained := .portion .yes {stillNeeded with amounts := some quantity}}

theorem future_employment_qualification_uses_the_expected_training_and_skills :
    (eligibleForTraining.appropriateAt at530 530).established false ∧
    (retraining.obligation at530).established ∧
    ({retraining with acquiredTrainingWillFitTheNamedOccupation := .no}.obligation at530).established false ∧
    openIssue ({retraining with acquiredSkillsWillFitTheNamedOccupation := .unknown}.obligation at530) ∧
    ({retraining with occupation.marital.unfairUnderMaritalCircumstances := .yes}.obligation at530).established false ∧
    ({retraining with successfulCompletionCanReasonablyBeExpected := .no}.obligation at530).established false := by decide

theorem the_differential_is_measured_only_from_the_bound_income_of_the_right_job :
    (currentReview.searchGround at530).established ∧
    (currentReview.differential at530).established ∧ currentReview.amountCents at530 = some 40000 ∧
    externalIncome.amountCents at530 = none ∧
    ({currentReview with earlier.hasChildcareMaintenanceForThisExtent := .yes}.differential at530).established false ∧
    openIssue ({currentReview with earlier.hasAgeMaintenanceForThisExtent := .unknown}.searchGround at530) ∧
    ({currentReview with currentIncome := some {current with earnsIncomeInAppropriateActivityForThisPeriod := .no}}.differential at530).established false := by decide

theorem an_ended_training_entitlement_is_an_earlier_ground_for_both_later_employment_routes :
    (currentReview.renewed at530 lostTraining true).established ∧
    (currentReview.renewed at530 lostTraining false).established ∧
    (currentReview.renewed at530 {lostTraining with ground := .hardship} true).established false ∧
    (currentReview.renewed at530 {lostTraining with ended := .known 560} true).established false ∧
    openIssue (currentReview.renewed at530 {lostTraining with priorSupportActuallyApplicableUnderThisSpecificGround := .unknown} false) := by decide

theorem actual_partial_sustainable_coverage_is_scoped_to_the_employment_and_its_loss :
    (history.partial at530).established ∧ history.amountCents at530 = some 80000 ∧
    (boundOldMoney {oldIncome with basis := .sustainablySecured oldTask.job 510 521}).amountCents at530 = none ∧
    dispute ((boundOldMoney {oldIncome with coveredCents := 0}).partial at530) ∧
    dispute ((boundOldMoney {oldIncome with coveredCents := 110000}).partial at530) ∧
    ({history with sustained := .whole .yes}.partial at530).established false ∧
    ({history with sustained := .nothing .yes}.noSustainedIncome at530).established ∧
    ({history with creditorTookLegallyRelevantEffortsToSecureMaintenance := .no}.partial at530).established false := by decide

#print axioms future_employment_qualification_uses_the_expected_training_and_skills
#print axioms the_differential_is_measured_only_from_the_bound_income_of_the_right_job
#print axioms an_ended_training_entitlement_is_an_earlier_ground_for_both_later_employment_routes
#print axioms actual_partial_sustainable_coverage_is_scoped_to_the_employment_and_its_loss

end GermanLegalLean.Verification.IndependentPostDivorceEmployment
