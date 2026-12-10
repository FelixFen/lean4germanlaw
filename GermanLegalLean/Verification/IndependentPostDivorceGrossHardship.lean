import GermanLegalLean.Statutes.BGB.PostDivorceGrossHardship

namespace GermanLegalLean.Verification.IndependentPostDivorceGrossHardship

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
open PostDivorceNeed PostDivorceAdjustment PostDivorceGrossHardship

private def localAssessment : AmountContext := ⟨claim,530⟩
private def optedOut : ChildSafeguards := ⟨localAssessment,[],.yes⟩
private def shortDuration : ShortMarriage := ⟨190,470,.yes,.yes⟩
private def establishedPartner : EstablishedPartnership := ⟨"Von beiden frühere Eheparteien verschiedene Partnerin L12",530,.yes⟩
private def actualOffense : Offence := ⟨"Konkret rechtlich geprüfte Tat O75",family.first,family.second,.obligor,
  .misdemeanor .yes .yes .yes,.known 420,.yes⟩
private def underlyingAct : CreditorAct := ⟨family.first,"Exakt behauptete Handlung G42",.known 390⟩
private def needCreation : SelfCreatedNeed := ⟨underlyingAct,.yes,.yes⟩
private def propertyInterests : IgnoredPropertyInterests := ⟨underlyingAct,family.second,"Konkret wirtschaftlich erhebliche Beteiligung E13",.yes,.yes⟩
private def failure : EarlierFamilyDutyBreach := ⟨family.first,"Nachgewiesene laufende Pflicht zum Familienunterhalt",
  .known 220,.known 290,.known 310,.yes,.yes,.yes,.yes,.unknown⟩
private def malice : BlameworthyConduct := ⟨underlyingAct,family.second,.yes,.yes⟩
private def other : ComparableGround := ⟨"Anderer bewerteter schwerwiegender Rechtsgrund P95",.known 445,.offence,.yes⟩
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def contested (g : Guard) : Bool := g.premises.any (·.evidence == Evidence.disputed)

theorem the_eight_possible_grounds_have_separate_legal_conditions :
    (shortDuration.applies at530).established ∧
    openIssue ({shortDuration with periodsOfEntitlementUnder1570Reviewed := .unknown}.applies at530) ∧
    (establishedPartner.applies at530).established ∧
    openIssue ({establishedPartner with atTime := 529}.applies at530) ∧
    (actualOffense.applies at530).established ∧
    ({actualOffense with classification := .misdemeanor .yes .yes .no}.applies at530).established false ∧
    ({actualOffense with classification := .felony .yes}.applies at530).established ∧
    ({actualOffense with victim := "Naher Angehöriger Name V91", victimRelation := .closeRelative .yes}.applies at530).established ∧
    ({actualOffense with victim := "Drittperson ohne Bezug", victimRelation := .other}.applies at530).established false ∧
    (needCreation.applies at530).established ∧
    ({needCreation with creationOfNeedIsLegallyWanton := .no}.applies at530).established false ∧
    (propertyInterests.applies at530).established ∧
    ({propertyInterests with affected := "Fremdes Vermögen"}.applies at530).established false ∧
    (failure.applies at530).established ∧
    ({failure with began := .known 185}.applies at530).established false ∧
    openIssue ({failure with separation := .known 290}.applies at530) ∧
    ({failure with separation := .known 290, lastBreachBeforeSeparationWhenTheyShareATick := .yes}.applies at530).established ∧
    (malice.applies at530).established ∧
    ({malice with clearlyAttributableToTheCreditor := .no}.applies at530).established false ∧
    (other.applies at530).established ∧
    openIssue ({other with comparablySeriousForThisCoverage := .unknown}.applies at530) := by decide

private def justification : GroundFinding := ⟨localAssessment,"Geprüfte grobe Unbilligkeit konkret 11",.offence actualOffense,.yes⟩
private def occurrenceDoesNotAloneJustify := {justification with continuedDutyIsGrosslyInequitablePreciselyBecauseOfThisGround := .no}
private def exactGrounds : ReviewOfGrossHardship := ⟨localAssessment,.yes,[justification],.yes⟩
private def disputeAmongGrounds := {exactGrounds with issues := [justification,occurrenceDoesNotAloneJustify]}
private def independentReason : GroundFinding := ⟨localAssessment,"Eigenständiger mutwilliger Grund 39",.needCreation needCreation,.yes⟩

theorem a_hard_case_ground_needs_its_own_gross_inequity_and_no_global_negation_from_one_negative_item :
    (justification.bound at530).established ∧ (occurrenceDoesNotAloneJustify.gross at530).established false ∧
    (exactGrounds.ground at530).established ∧
    contested (disputeAmongGrounds.ground at530) ∧
    ({disputeAmongGrounds with issues := disputeAmongGrounds.issues ++ [independentReason]}.ground at530).established ∧
    openIssue ({exactGrounds with issues := [occurrenceDoesNotAloneJustify], otherCausesCompletelyAssessed := .unknown}.ground at530) ∧
    ({exactGrounds with issues := [occurrenceDoesNotAloneJustify]}.ground at530).established false := by decide

private def denial : RemedyAssessment := ⟨localAssessment,.deny,optedOut,.yes,.yes⟩
private def amount : AmountReduction := ⟨localAssessment,90000,25000,.yes⟩
private def reduction := {denial with measure := .reduce (some amount)}
private def child : Child := ⟨claim,"Kind S42 beider konkreter Ehegatten",.known 300,.yes⟩
private def interests := {optedOut with children := [⟨child,530,.yes,.no⟩]}
private def hardEnd := {denial with measure := .limitDuration (some 530) .yes}

theorem remedy_availability_selection_amount_and_fairness_for_children_remain_separate :
    denial.resultCents exactGrounds at530 = some 0 ∧
    reduction.resultCents exactGrounds at530 = some 25000 ∧
    ({reduction with legallySelectedForThisCase := .unknown}.justified exactGrounds at530).established ∧
    openIssue ({reduction with legallySelectedForThisCase := .unknown}.effect exactGrounds at530) ∧
    ({denial with children := interests}.effect exactGrounds at530).established false ∧
    contested ({reduction with measure := .reduce (some {amount with enforceableAfterReductionCents := 95000})}.amount exactGrounds at530) ∧
    (hardEnd.pastEnd exactGrounds at530).established ∧
    ({hardEnd with measure := .limitDuration (some 531) .yes}.pastEnd exactGrounds at530).established false ∧
    openIssue ({hardEnd with measure := .limitDuration none .unknown}.pastEnd exactGrounds at530) := by decide

private def disagreement := currentAmountConflicts [denial,reduction] exactGrounds at530
private def movedTime := {reduction with context.atTime := 531}
private def otherPortion := {reduction with context.subject.portion := "Fremder bestimmter Anspruchsteil"}

theorem selected_conflicting_amounts_are_same_context_and_actual_time :
    (disagreement.map (fun c => (c.firstCents,c.secondCents))) = [(0,25000)] ∧
    (currentAmountConflicts [hardEnd,reduction] exactGrounds at530).length = 1 ∧
    (currentAmountConflicts [denial,movedTime,otherPortion] exactGrounds at530).isEmpty ∧
    (currentAmountConflicts [denial,{reduction with legallySelectedForThisCase := .unknown}] exactGrounds at530).isEmpty ∧
    (currentAmountConflicts [denial,{hardEnd with measure := .limitDuration (some 531) .yes}] exactGrounds at530).isEmpty := by decide

#print axioms selected_conflicting_amounts_are_same_context_and_actual_time
#print axioms the_eight_possible_grounds_have_separate_legal_conditions
#print axioms a_hard_case_ground_needs_its_own_gross_inequity_and_no_global_negation_from_one_negative_item
#print axioms remedy_availability_selection_amount_and_fairness_for_children_remain_separate

end GermanLegalLean.Verification.IndependentPostDivorceGrossHardship
