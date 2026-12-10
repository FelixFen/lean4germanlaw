import GermanLegalLean.Statutes.BGB.PostDivorceTraining

namespace GermanLegalLean.Verification.IndependentPostDivorceTraining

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
open PostDivorceEmployment PostDivorceTraining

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
private def school : Program := ⟨{retraining with planned := .education},.known 510,.yes,.yes,.yes⟩
private def omitted : InterruptedEducation :=
  ⟨claim,"Konkret frühere kaufmännische Schulausbildung",.school,.notStarted (.known 175),.expectingThisMarriage .yes,.yes,.unknown⟩
private def during := {omitted with action := .abandoned (.known 290), phase := .duringThisMarriage .unknown}
private def normal : CourseLimit := ⟨claim,school.qualification.course,510,550,.yes,.noneApplicable .yes⟩
private def education : EducationMaintenance := ⟨school,.initial omitted,normal⟩
private def atLimit := {normal with customaryCompletionUntil := 530}
private def expanded := {atLimit with delay := .adjusted 580 .yes .yes}
private def disputedEnd := {atLimit with delay := .adjusted 520 .yes .yes}
private def compared (g : Guard) : Bool := g.gaps.any (·.evidence == Evidence.disputed)

theorem education_is_real_and_the_marital_interruption_belongs_to_the_right_phase :
    (education.applies at530).established ∧
    ({education with route := .initial during}.applies at530).established ∧
    ({education with route := .initial {during with action := .abandoned (.known 475)}}.applies at530).established false ∧
    ({education with program.startedAsSoonAsLegallyPossible := .no}.applies at530).established false ∧
    ({education with program.qualification.successfulCompletionCanReasonablyBeExpected := .no}.applies at530).established false ∧
    openIssue ({education with route := .initial {omitted with subject.portion := "Anderer Anspruch"}}.applies at530) := by decide

theorem actual_marriage_delay_can_extend_the_ordinary_legal_limit :
    ({education with limit := atLimit}.applies at530).established false ∧
    ({education with limit := expanded}.applies at530).established ∧
    compared ({education with limit := disputedEnd}.applies at530) ∧
    openIssue ({education with limit := {atLimit with delay := .unknown}}.applies at530) ∧
    (education.applies at530).established := by decide

private def compensateTraining : EducationMaintenance :=
  ⟨{school with qualification.planned := .retraining},.remedy "Ein ehebedingt verlorener Berufsaufstieg" .yes .yes,normal⟩

theorem independently_qualifying_retraining_need_not_reanimate_an_unstarted_schooling :
    (compensateTraining.applies at530).established ∧
    ({compensateTraining with program.qualification.planned := .furtherEducation}.applies at530).established ∧
    ({compensateTraining with route := .remedy "Ein unabhängig aufgegebener Berufsaufstieg" .no .yes}.applies at530).established false ∧
    ({compensateTraining with route := .remedy "Ein ehebedingt verlorener Berufsaufstieg" .yes .no}.applies at530).established false ∧
    openIssue ({compensateTraining with route := .remedy "Ein ehebedingt verlorener Berufsaufstieg" .unknown .yes}.applies at530) := by decide

private def afterTraining : SubsequentEmployment := ⟨claim,school.qualification.course,.known 520,"Höhere neue Qualifikation",.yes,.yes,
  .yes,.unknown,task.job,.yes,.yes⟩
private def narrowedJob := {task with factors.correspondsToTraining := .no, factors.correspondsToSkills := .no}
private def beforeTargetedCorrection := {currentReview with currentIncome := some {current with occupation := narrowedJob}}

theorem a_completed_higher_level_changes_only_the_proper_follow_up_test :
    (beforeTargetedCorrection.differential at530).established false ∧
    (afterTraining.appropriateWithoutHigherLevel narrowedJob at530).established ∧
    afterTraining.supplementAmount beforeTargetedCorrection at530 = some 40000 ∧
    ({afterTraining with supportActuallyRequestedUnder1573 := .no}.excludesHigherLevel at530).established false ∧
    ({afterTraining with ended := .known 545}.excludesHigherLevel at530).established false ∧
    ({afterTraining with jobAssessedWithoutHigherLevel := "Arbeit bei anderer Firma"}.supplementAmount
      beforeTargetedCorrection at530) = none ∧
    openIssue ({afterTraining with ended := .known 530}.excludesHigherLevel at530) := by decide

private def serious : OtherHardship := ⟨claim,530,"Unabhängig geprüfter erheblicher Betreuungshinderungsgrund",.yes,.yes,.no,.yes,.yes⟩

theorem breakdown_causation_and_actual_inequity_are_independent_predicates :
    (serious.ground at530).established ∧
    ({serious with reasonReliedOnSolelyBecauseItCausedMarriageBreakdown := .yes}.ground at530).established false ∧
    ({serious with employmentCannotBeExpectedDueToThisReasonForClaimedExtent := .no}.ground at530).established false ∧
    openIssue ({serious with interestsOfBothSpousesWereCompared := .unknown}.ground at530) ∧
    ({serious with denyingSupportWouldBeGrosslyInequitable := .no}.ground at530).established false ∧
    openIssue ({serious with atTime := 529}.ground at530) := by decide

#print axioms education_is_real_and_the_marital_interruption_belongs_to_the_right_phase
#print axioms actual_marriage_delay_can_extend_the_ordinary_legal_limit
#print axioms independently_qualifying_retraining_need_not_reanimate_an_unstarted_schooling
#print axioms a_completed_higher_level_changes_only_the_proper_follow_up_test
#print axioms breakdown_causation_and_actual_inequity_are_independent_predicates

end GermanLegalLean.Verification.IndependentPostDivorceTraining
