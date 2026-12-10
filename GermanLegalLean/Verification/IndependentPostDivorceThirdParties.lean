import GermanLegalLean.Statutes.BGB.PostDivorceThirdParties

namespace GermanLegalLean.Verification.IndependentPostDivorceThirdParties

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


open PostDivorceThirdParties
open PostDivorceNeed (AmountContext)

private def pending (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := pending g && g.gaps.any (·.evidence == Evidence.disputed)
private def context : AmountContext := ⟨claim,530⟩
private def couple : Key := ⟨"Zweite Ehe RM77",claim.debtor,"Neue Eheperson Ina Neumann"⟩
private def joint : RemarriageCommunity :=
  ⟨claim,couple,couple.second,.known 504,"Nachweisbar gemeinsame Masse T19",530,.yes,.yes,.unknown⟩
private def estate : SharedEstateAssessment := ⟨context,joint.sameCommunity,300025,.yes⟩
private def disputedJoint := {joint with marriedInThisSpecificCommunityAtReview := .unknown}
private def parallelClaim : NeedOnBothSides :=
  ⟨context,joint.sameCommunity,"Minderjähriger Sohn der neuen Eheperson",couple.second,.descendant 1,.yes,.yes,.yes,.yes⟩

theorem section_1583_uses_the_whole_identified_pool_for_maintenance_and_the_second_claim_is_independent :
    (joint.applies at530).established ∧ estate.includedCents joint at530 = some 300025 ∧
    pending (disputedJoint.applies at530) ∧ estate.includedCents disputedJoint at530 = none ∧
    ({joint with wedding := .known 465}.applies at530).established false ∧
    ({joint with wedding := .known 535}.applies at530).established false ∧
    pending ({estate with community := "Unbeteiligte Vermögensmasse"}.usable joint at530) ∧
    (parallelClaim.qualified joint at530).established ∧
    ({parallelClaim with debtorOfOtherClaim := claim.debtor}.qualified joint at530).established false ∧
    pending ({parallelClaim with oldSpouseActuallyNeedsSupportUnderApplicableLaw := .unknown}.qualified joint at530) := by decide

private def parent : QualifyingRelative := ⟨context,"Konkrete bedingt unterhaltsverpflichtete Mutter",.ascendant 1,.yes,.yes⟩
private def proposed : PriorityReview := ⟨context,parent,.yes,.given ⟨context,178500,64200,.yes⟩,.unknown,.unknown⟩
private def paidByFormer := {proposed with priority := .given ⟨context,178500,178500,.yes⟩}
private def allFromRelative := {proposed with priority := .given ⟨context,178500,0,.yes⟩}

theorem statutory_precedence_changes_by_the_actual_payment_share_and_requires_the_right_relative :
    proposed.paidPortions at530 = some (64200,114300) ∧
    (proposed.formerGoesFirstForSome at530).established ∧ (proposed.relativeGoesFirstForSome at530).established ∧
    (paidByFormer.relativeGoesFirstForSome at530).established false ∧
    (allFromRelative.formerGoesFirstForSome at530).established false ∧
    ({proposed with relative.verifiedRelativeOfTheMaintenanceCreditor := .no}.relativeGoesFirstForSome at530).established false :=
  by decide

private def deferred : ReplacementReview := ⟨context,claim.debtor,parent.person,.known 504,.substantiallyHindered .yes,.yes⟩
private def partialPayment : RelativePayment := ⟨context,parent.person,claim.creditor,claim.debtor,.known 512,some 52100,.unknown,.yes,.yes,.unknown⟩
private def after := {deferred with firstRelevantAt := .known 517}
private def moneyWithoutAmount : RelativePayment :=
  {partialPayment with
    creditedToTheConcreteSubstituteClaimCents := none
    positiveQualifiedPerformanceIndependentlyEstablished := .yes
    amountLegallyAttributedToThisSpecificObligation := .unknown}
private def recovery : SubsequentAssertion := ⟨context,parent.person,claim.debtor,530,.known 524,.no,.unknown⟩

theorem replacement_recovery_requires_the_actual_performance_and_protects_the_original_creditor :
    (deferred.owed proposed at530).established ∧ partialPayment.passedCents deferred proposed at530 = some 52100 ∧
    (partialPayment.transfers after proposed at530).established false ∧
    pending ({partialPayment with receivedBy := "Nicht betroffener Angehöriger"}.transfers deferred proposed at530) ∧
    disputed ({partialPayment with creditedToTheConcreteSubstituteClaimCents := some 64201}.measuredTransfer deferred proposed at530) ∧
    (recovery.allowed partialPayment deferred proposed at530).established ∧
    ({recovery with harmsTheOriginalMaintenanceCreditor := .yes}.allowed partialPayment deferred proposed at530).established false :=
  by decide

private def noExactProration : PriorityReview :=
  {proposed with
    priority := .unknown
    formerSpouseCapableForPositivePortion := .yes
    formerSpouseIncapableForPositivePortion := .yes}

theorem independent_positive_portions_and_actual_positive_substitution_have_unmeasured_extent :
    (noExactProration.formerGoesFirstForSome at530).established ∧
    (noExactProration.relativeGoesFirstForSome at530).established ∧
    noExactProration.paidPortions at530 = none ∧
    disputed ({paidByFormer with formerSpouseIncapableForPositivePortion := .yes}.relativeGoesFirstForSome at530) ∧
    (deferred.owed noExactProration at530).established ∧
    (moneyWithoutAmount.transfers deferred noExactProration at530).established ∧
    moneyWithoutAmount.passedCents deferred noExactProration at530 = none ∧
    pending ({moneyWithoutAmount with positiveQualifiedPerformanceIndependentlyEstablished := .unknown}.transfers deferred noExactProration at530) ∧
    disputed ({moneyWithoutAmount with creditedToTheConcreteSubstituteClaimCents := some 0, amountLegallyAttributedToThisSpecificObligation := .yes}.transfers deferred noExactProration at530) :=
  by decide

#print axioms section_1583_uses_the_whole_identified_pool_for_maintenance_and_the_second_claim_is_independent
#print axioms statutory_precedence_changes_by_the_actual_payment_share_and_requires_the_right_relative
#print axioms replacement_recovery_requires_the_actual_performance_and_protects_the_original_creditor
#print axioms independent_positive_portions_and_actual_positive_substitution_have_unmeasured_extent

end GermanLegalLean.Verification.IndependentPostDivorceThirdParties
