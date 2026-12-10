import GermanLegalLean.Statutes.BGB.PostDivorceAdjustment

namespace GermanLegalLean.Verification.IndependentPostDivorceAdjustment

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
open PostDivorceEmployment PostDivorceNeed PostDivorceMeasure PostDivorceAdjustment

private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def task : Employment := ⟨claim,"Bezeichnete angemessene vertragliche Tätigkeit S48",530,⟨.yes,.yes,.yes,.yes,.yes⟩,⟨.yes,.yes,.no⟩⟩
private def oldTask := {task with assessedAt := 510}
private def eligibleForTraining := {task with factors.correspondsToTraining := .no, factors.correspondsToSkills := .no}
private def retraining : QualificationDuty := ⟨claim,530,.retraining,"Rechtlich erforderliche zusätzliche berufliche Qualifizierung LP69",
  eligibleForTraining,.yes,.yes,.yes,.yes⟩
private def localAmount : AmountContext := ⟨claim,530⟩
private def marital : LivingStandard := ⟨localAmount,.yes⟩
private def measured (id : String) (amount : Nat) : ActualCost := ⟨localAmount,id,amount,.yes⟩
private def ordinaryNeeds : Cost := ⟨localAmount,"Lebensgrundbedarf H24",.ordinary "Haushalt und Miete" .yes,
  some (measured "Lebensgrundbedarf H24" 100000)⟩
private def onlyKnownCost : LivingNeed := ⟨marital,[ordinaryNeeds],.yes,.yes,.yes⟩
private def safeguarded : ChildSafeguards := ⟨localAmount,[],.yes⟩
private def maritalConsideration : Factors := ⟨localAmount,.yes,.yes,.yes,.yes,.yes⟩
private def reduce : EquityAssessment := ⟨localAmount,.monetary,.yes,safeguarded,maritalConsideration,.yes⟩
private def term : EquityAssessment := ⟨localAmount,.duration,.yes,safeguarded,maritalConsideration,.yes⟩
private def reasonable : AppropriateAmount := ⟨localAmount,75000,.yes⟩
private def amount : Reduction := ⟨reduce,onlyKnownCost,some reasonable⟩
private def time : LimitDate := ⟨localAmount,500,554,.yes⟩
private def limit : TimeLimit := ⟨term,some time⟩
private def both : CombinedLimit := ⟨amount,limit,safeguarded,.yes⟩
private def child : Child := ⟨claim,"Gemeinschaftliches Kind B20",.known 289,.yes⟩
private def interests : EntitledChild := ⟨child,530,.yes,.yes⟩
private def jeopardized := {interests with interestsPreservedDespiteThisAdjustment := .no}
private def checkedChildren : ChildSafeguards := {safeguarded with children := [interests]}
private def sameChildDisagreement := {safeguarded with children := [interests,jeopardized]}
private def beforeCareChanged := {jeopardized with assessedAt := 529}
private def disputed (g : Guard) : Bool := g.premises.any (·.evidence == Evidence.disputed)

theorem amount_and_time_are_independent_until_a_joint_justification_is_proved :
    amount.adjustedCents at530 = some 75000 ∧
    (limit.measured at530).established ∧ (limit.lapsed at530).established false ∧
    both.extentCents at530 = some 75000 ∧
    ({both with limit.cutoff := none}.extentCents at530) = none ∧
    ({both with limit.cutoff := some {time with expiresFrom := 530}}.extentCents at530) = some 0 ∧
    ({both with reduction.amount := none, limit.cutoff := some {time with expiresFrom := 530}}.extentCents at530) = some 0 ∧
    ({both with interplayOfBothIndividuallyQualifiedEffects := .no}.applies at530).established false ∧
    disputed ({amount with amount := some {reasonable with reasonableLivingNeedCents := 105000}}.measured at530) := by decide

theorem current_child_interests_stop_or_open_the_matching_adjustment :
    ({reduce with childSafeguards := checkedChildren}.ground at530 .monetary).established ∧
    ({reduce with childSafeguards.children := [jeopardized]}.ground at530 .monetary).established false ∧
    disputed ({reduce with childSafeguards := sameChildDisagreement}.ground at530 .monetary) ∧
    ({reduce with childSafeguards.children := [interests,beforeCareChanged]}.ground at530 .monetary).established ∧
    openIssue ({term with childSafeguards.allPotentiallyEntrustedCommonChildrenConsidered := .unknown}.ground at530 .duration) ∧
    ({both with jointChildSafeguards.children := [jeopardized]}.applies at530).established false := by decide

private def future := {time with entitlementBeganAt := 550, expiresFrom := 600}
private def futureCombined := {both with limit.cutoff := some future}

theorem a_future_entitlement_start_does_not_produce_a_current_monetary_amount :
    (futureCombined.limit.assessment.ground at530 .duration).established ∧
    disputed (futureCombined.limit.measured at530) ∧
    openIssue (futureCombined.limit.lapsed at530) ∧
    futureCombined.extentCents at530 = none := by decide

#print axioms amount_and_time_are_independent_until_a_joint_justification_is_proved
#print axioms current_child_interests_stop_or_open_the_matching_adjustment
#print axioms a_future_entitlement_start_does_not_produce_a_current_monetary_amount

end GermanLegalLean.Verification.IndependentPostDivorceAdjustment
