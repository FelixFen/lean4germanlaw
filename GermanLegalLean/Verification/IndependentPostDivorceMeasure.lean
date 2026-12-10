import GermanLegalLean.Statutes.BGB.PostDivorceMeasure

namespace GermanLegalLean.Verification.IndependentPostDivorceMeasure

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
open PostDivorceEmployment PostDivorceTraining PostDivorceNeed PostDivorceMeasure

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
private def health : Cost := ⟨localAmount,"Krankenversicherung KV11",.insurance .illness "Police KV18" .yes none,
  some (measured "Krankenversicherung KV11" 8500)⟩
private def care : Cost := ⟨localAmount,"Pflegeversicherung PV11",.insurance .longTermCare "Police PV17" .yes none,
  some (measured "Pflegeversicherung PV11" 3500)⟩
private def oldAge : ExistingGround := ⟨localAmount,.age,.yes⟩
private def excludedGround : ExistingGround := ⟨localAmount,.training,.yes⟩
private def pension : Cost := ⟨localAmount,"Freiwillige Altersvorsorge DV13",.insurance .age "Police DV18" .yes (some ⟨localAmount,[oldAge],.unknown⟩),
  some (measured "Freiwillige Altersvorsorge DV13" 12000)⟩
private def pensionOnlyFromTraining : Cost := { pension with kind := .insurance .age "Police DV18" .yes (some ⟨localAmount,[excludedGround],.yes⟩) }
private def educational : Cost := ⟨localAmount,"Maßnahmenkosten St33",.education ⟨localAmount,retraining.course,[.obligation retraining],.unknown⟩ .yes,
  some (measured "Maßnahmenkosten St33" 6000)⟩
private def combinedNeeds : LivingNeed := ⟨marital,[ordinaryNeeds,health,care,pension,educational],.yes,.yes,.yes⟩
private def income : IncomeSlice := ⟨localAmount,"Geprüfter anrechenbarer Erwerb N18","Tatsächlicher Entgeltgrund Z18",65000,.yes,.ordinarilyCredited .yes⟩
private def knownResources : Ledger := ⟨localAmount,0,.unknown,[.income income],.yes,.yes,.yes⟩

-- The statutory claim scope and comparison with actual resources are both evaluated.
theorem insurance_and_qualification_costs_lead_to_exact_need_only_on_the_bound_grounds :
    (health.category marital at530).established ∧ (care.category marital at530).established ∧
    (pension.category marital at530).established ∧
    (pensionOnlyFromTraining.category marital at530).established false ∧
    (educational.category marital at530).established ∧
    openIssue ({educational with kind := .education ⟨localAmount,"Fremde Fortbildung",[.obligation retraining],.unknown⟩ .yes}.category marital at530) ∧
    combinedNeeds.exact at530 = some 130000 ∧
    combinedNeeds.remainingAfterOwnResources knownResources at530 = some 65000 ∧
    combinedNeeds.remainingAfterOwnResources {knownResources with fullMaintenanceCents := 130001, fullLegallyAssessed := .yes} at530 = none := by decide

private def differentLegalPosition := {combinedNeeds with costs := [ordinaryNeeds,pensionOnlyFromTraining]}
private def unresolvedPension : Cost := {pensionOnlyFromTraining with kind := .insurance .age "Police DV18" .yes (some ⟨localAmount,[excludedGround],.unknown⟩)}
private def independentPension : Cost := {pensionOnlyFromTraining with kind := .insurance .age "Police DV18" .yes (some ⟨localAmount,[excludedGround,oldAge],.unknown⟩)}

theorem established_exclusion_gives_zero_without_closing_unchecked_entitlements :
    (ordinaryNeeds.exact marital at530).2 = some 100000 ∧
    (pensionOnlyFromTraining.category marital at530).established false ∧
    differentLegalPosition.verifiedMinimum at530 = some 100000 ∧
    differentLegalPosition.exact at530 = some 100000 ∧
    openIssue (unresolvedPension.category marital at530) ∧
    ({differentLegalPosition with costs := [ordinaryNeeds,unresolvedPension]}.exact at530) = none ∧
    ({differentLegalPosition with costs := [ordinaryNeeds,independentPension]}.exact at530) = some 112000 := by decide

private def benefit : SocialBenefit := ⟨localAmount,"Tatsächlich unfallbedingte Anpassung A46","Förderleistung zur genau dieser Anpassung",
  .known 522,4600,.yes,.yes,.no⟩
private def damagedHealth : Cost := ⟨localAmount,benefit.expense,.injuryExpense "Konkrete Unfallfolgen U15" .yes (some benefit),none⟩
private def counterproof : Cost := {damagedHealth with price := some (measured benefit.expense 3200)}
private def minimumNeeds := {combinedNeeds with costs := [ordinaryNeeds,damagedHealth]}

theorem a_legally_bound_benefit_proves_a_rebuttable_floor_and_not_the_full_expense :
    (damagedHealth.presumption marital at530).2 = some 4600 ∧
    (damagedHealth.exact marital at530).2 = none ∧
    minimumNeeds.verifiedMinimum at530 = some 104600 ∧ minimumNeeds.exact at530 = none ∧
    (counterproof.presumption marital at530).1.established false ∧
    (counterproof.exact marital at530).2 = some 3200 ∧
    openIssue ({damagedHealth with kind := .injuryExpense "Konkrete Unfallfolgen U15" .yes (some {benefit with expense := "Andere Leistungssache"})}.presumption marital at530).1 ∧
    ({damagedHealth with kind := .injuryExpense "Konkrete Unfallfolgen U15" .yes (some {benefit with actuallyTaken := .known 540})}.presumption marital at530).1.established false := by decide

private def unnamedPolicy : Cost := {health with kind := .insurance .illness "" .yes none}

theorem a_missing_policy_identity_cannot_be_counted_as_excluded_expense :
    (health.category marital at530).established ∧
    openIssue (unnamedPolicy.category marital at530) ∧
    ({differentLegalPosition with costs := [ordinaryNeeds,unnamedPolicy]}.exact at530) = none ∧
    ({differentLegalPosition with costs := [ordinaryNeeds,unnamedPolicy]}.verifiedMinimum at530) = some 100000 := by decide

private def otherRoute : QualificationDuty := {retraining with necessaryForTakingUpThisAppropriateOccupation := .no}
private def actualEducation : EducationMaintenance :=
  ⟨⟨otherRoute,.known 500,.yes,.yes,.yes⟩,.remedy "Ehebedingt verlorene fachliche Einstiegschance" .yes .yes,
    ⟨claim,retraining.course,500,570,.yes,.noneApplicable .yes⟩⟩
private def alternateEducationalCost : Cost :=
  {educational with kind := .education ⟨localAmount,retraining.course,[.obligation otherRoute,.maintenance actualEducation],.unknown⟩ .yes}
private def unresolvedEducationalCost : Cost :=
  {educational with kind := .education ⟨localAmount,retraining.course,[.obligation otherRoute],.unknown⟩ .yes}
private def rejectedEducationalCost : Cost :=
  {educational with kind := .education ⟨localAmount,retraining.course,[.obligation otherRoute],.yes⟩ .yes}

theorem an_independent_training_entitlement_supports_the_cost_despite_a_rejected_duty :
    (otherRoute.obligation at530).established false ∧
    (actualEducation.applies at530).established ∧
    (alternateEducationalCost.exact marital at530).2 = some 6000 ∧
    openIssue (unresolvedEducationalCost.category marital at530) ∧
    (rejectedEducationalCost.category marital at530).established false ∧
    ({differentLegalPosition with costs := [ordinaryNeeds,rejectedEducationalCost]}.exact at530) = some 100000 ∧
    ({differentLegalPosition with costs := [ordinaryNeeds,alternateEducationalCost]}.exact at530) = some 106000 := by decide

#print axioms an_independent_training_entitlement_supports_the_cost_despite_a_rejected_duty
#print axioms a_missing_policy_identity_cannot_be_counted_as_excluded_expense
#print axioms insurance_and_qualification_costs_lead_to_exact_need_only_on_the_bound_grounds
#print axioms established_exclusion_gives_zero_without_closing_unchecked_entitlements
#print axioms a_legally_bound_benefit_proves_a_rebuttable_floor_and_not_the_full_expense

end GermanLegalLean.Verification.IndependentPostDivorceMeasure
