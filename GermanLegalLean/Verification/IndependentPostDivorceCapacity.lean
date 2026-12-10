import GermanLegalLean.Statutes.BGB.PostDivorceCapacity

namespace GermanLegalLean.Verification.IndependentPostDivorceCapacity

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
open PostDivorceNeed PostDivorceCapacity

private def now : AmountContext := ⟨claim,530⟩
private def full : CapacityAmounts := ⟨now,family.second,60000,130000,80000,10000,.yes,.yes,.yes,.yes,.yes⟩
private def unprotected : MeansReview := ⟨now,.yes,some full,[],.yes,.yes,.unknown⟩
private def liquid : DebtorAsset := ⟨now,family.second,"Klar getrennte gebundene Vermögensposition W20","Dort klar abgrenzbarer Teilbetrag S88",.yes,20000,.currentlyAvailable .yes⟩
private def makesCapacity := {unprotected with assets := [liquid]}
private def deniedLiquidity := {liquid with holding := .currentlyAvailable .no}
private def contradictory := {unprotected with assets := [liquid,deniedLiquidity]}
private def unspecifiedAmount := {liquid with holding := .requiresRealization .unknown .no .yes .no}
private def proper : EquitablePortion := ⟨now,.yes,.yes,.yes,some 33000,.yes⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def dispute (g : Guard) : Bool := g.premises.any (·.evidence == Evidence.disputed)

theorem the_obligors_adequate_maintenance_and_other_fixed_obligations_determine_risk_without_double_counting :
    full.requiredAtFullPay = 150000 ∧ (unprotected.endangered at530).established ∧
    (makesCapacity.endangered at530).established false ∧
    (makesCapacity.confirmedAssetTotal at530) = 20000 ∧
    ({makesCapacity with allRelevantAssetsReviewed := .unknown}.endangered at530).established false ∧
    openIssue ({unprotected with allRelevantAssetsReviewed := .unknown}.endangered at530) ∧
    openIssue ({unprotected with measured := some {full with debtor := "Andere Schuldnerperson"}}.endangered at530) ∧
    openIssue ({unprotected with measured := some {full with protectedOwnNeedAndOtherObligationsDoNotOverlap := .no}}.endangered at530) ∧
    dispute ({makesCapacity with fullSupportWouldEndangerAdequateOwnMaintenanceLegallyAssessed := .yes}.endangered at530) := by decide

private def uneconomic := {liquid with holding := .requiresRealization .no .yes .unknown .unknown}
private def unreasonable := {liquid with holding := .requiresRealization .yes .no .yes .yes}

theorem asset_exceptions_and_the_final_equitable_amount_are_individual_legal_results :
    (uneconomic.excused at530).established ∧ (uneconomic.contribution at530).2 = 0 ∧
    (unreasonable.excused at530).established ∧ (unreasonable.contribution at530).2 = 0 ∧
    openIssue (unspecifiedAmount.contribution at530).1 ∧
    proper.amountCents unprotected at530 = some 33000 ∧
    ({proper with equitableCents := none}.ground unprotected at530).established ∧
    ({proper with equitableCents := none}.amountCents unprotected at530) = none ∧
    dispute ({proper with equitableCents := some 75000}.measured unprotected at530) ∧
    openIssue ({proper with needsOfBothFormerSpousesActuallyTakenIntoAccount := .unknown}.ground unprotected at530) ∧
    proper.amountCents makesCapacity at530 = none := by decide

private def additional := {liquid with property := "Unabhängig und abschließend geprüfter freier Sparbestand", position := "Rechtlich anderer Vermögensteil"}
private def negativeForAnotherTime := {deniedLiquidity with context.atTime := 529}

theorem disputed_current_availability_does_not_count_and_other_resources_remain_independent :
    (liquid.contribution at530).1.established ∧ (deniedLiquidity.contribution at530).1.established false ∧
    contradictory.confirmedAssetTotal at530 = 0 ∧
    openIssue (contradictory.endangered at530) ∧ dispute (contradictory.endangered at530) ∧
    ({contradictory with assets := contradictory.assets ++ [additional]}.endangered at530).established false ∧
    ({contradictory with assets := [liquid,negativeForAnotherTime]}.endangered at530).established false := by decide

#print axioms the_obligors_adequate_maintenance_and_other_fixed_obligations_determine_risk_without_double_counting
#print axioms asset_exceptions_and_the_final_equitable_amount_are_individual_legal_results
#print axioms disputed_current_availability_does_not_count_and_other_resources_remain_independent

end GermanLegalLean.Verification.IndependentPostDivorceCapacity
