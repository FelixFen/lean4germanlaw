import GermanLegalLean.Statutes.BGB.PostDivorceEstate

namespace GermanLegalLean.Verification.IndependentPostDivorceEstate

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


open PostDivorceEstate
open Std.Internal (mkRat)

set_option maxRecDepth 38000
set_option maxHeartbeats 160000000

private def pending (g : Guard) : Bool := !g.established && !g.established false
private def disputed (g : Guard) : Bool := pending g && g.gaps.any (·.evidence == Evidence.disputed)
private def actualEstate : IntestateSuccession.Context :=
  ⟨"Erbfall Q38","Tatsächlich festgestellter Tod der bisherigen unterhaltspflichtigen Person",claim.debtor,"Nachlass N16",516,605,.yes,.yes,.no⟩
private def eKey := CompulsoryShareBasics.estateKey actualEstate
private def actualHeir : CompulsoryShareBasics.LiableHeir := ⟨eKey,"Tatsächlicher Erbe Jona Ceylan",.yes⟩
private def debt : EstateReview := ⟨claim,actualEstate,actualHeir,.yes,.unknown,.unknown⟩
private def anotherEstate := {actualHeir with estate.caseId := "Fremder eindeutig verschiedener Erbfall"}
private def fakeHeir := {debt with heir := anotherEstate}
private def ambiguousMark := {at530 with claimedAt := 516}

theorem the_actual_estate_obligation_drops_the_personal_limit_without_supplying_the_fictitious_cap :
    (debt.passes at530).established ∧ (debt.noPersonalCapacityLimitation at530).established ∧
    debt.limit at530 .unknown = none ∧ pending (fakeHeir.passes at530) ∧
    pending ({debt with heir.inheritsThisEstateAtTheRelevantTime := .unknown}.passes at530) ∧
    pending ({debt with estate.decedent := claim.creditor}.passes at530) ∧
    (debt.passes {at530 with claimedAt := 515}).established false ∧ pending (debt.passes ambiguousMark) ∧
    ({debt with consequenceUnderReviewFollowsDeathWithinSameTick := .yes}.passes ambiguousMark).established :=
  by decide

private def live (person : String) : IntestateSuccession.Person := ⟨person,{atFall := .living}⟩
private def son := "Konkreter lebender Sohn des Erblassers Arthur Umland"
private def soleDescendant : IntestateSuccession.Family := {
  people := [live claim.creditor,live son]
  legalRelationshipsReviewed := .yes
  descendants := ⟨[.line son .yes .yes []],.yes⟩
  parents := {noEligibleSecondOrder := .yes}
  grandparents := {noEligibleThirdOrder := .yes,noLivingGrandparent := .yes}
}
private def spouseInHypothesis : IntestateSuccession.Spouse := {
  id := claim.creditor
  existingMarriageAtFall := .yes
  divorceRequirements := .no
  decedentEntitledToAnnulment := .no
  separationOfProperty := .yes
  adjustmentUnder1371 := .finalSpouseShare (mkRat 1 2)
}
private def hypotheticalInventory : IntestateSuccession.Facts := ⟨actualEstate,soleDescendant,some spouseInHypothesis,.yes,[],[]⟩
private def hypothetical : HypotheticalFamily := ⟨claim,hypotheticalInventory,.yes,.yes,.no,.no⟩
private def value : CompulsoryShareBasics.Valuation := ⟨⟨eKey,claim.creditor⟩,516,18640032,"EUR",.yes⟩
private def assessment : CeilingAssessment := .derived hypothetical value .yes
private def unmeasured := CeilingAssessment.derived hypothetical {value with atDeath := 517} .yes
private def waived := CeilingAssessment.derived {hypothetical with possibleWaiverAppliesInThisHypothesis := .yes} value .yes
private def balance : BalanceEvidence := ⟨claim,eKey,530,2700000,570004,.yes⟩

theorem an_exact_compulsory_share_ceiling_excludes_the_property_regime_and_bounds_only_remaining_amounts :
    debt.limit at530 assessment = some (mkRat 2330004 1) ∧
    debt.limit at530 unmeasured = none ∧
    debt.limit at530 (.derived hypothetical value .unknown) = none ∧
    (balance.remainingSubjectToTheCap debt at530 assessment).2 = some (mkRat 1760000 1) ∧
    ({balance with outstandingCents := 800000}.remainingSubjectToTheCap debt at530 assessment).2 = some (mkRat 800000 1) :=
  by decide

private def priorZero : PriorCapacityResult := ⟨claim,511,0,.yes⟩
private def allSpent := {balance with totalAmountAlreadyAppliedAgainstThisCeilingCents := 2330004}
private def overSpending := {balance with totalAmountAlreadyAppliedAgainstThisCeilingCents := 2330005}
private def waivedWithoutValuation := CeilingAssessment.derived
  {hypothetical with possibleWaiverAppliesInThisHypothesis := .yes}
  {value with completeLegallyAppraisedNetEstateUnder2311 := .unknown} .unknown

theorem an_independently_confirmed_zero_capacity_and_hypothetical_exclusion_have_distinct_legal_objects :
    (priorZero.applies debt at530).established ∧ priorZero.personalAmountPayableCents = 0 ∧
    (debt.noPersonalCapacityLimitation at530).established ∧
    debt.limit at530 waived = some (mkRat 0 1) ∧ debt.limit at530 waivedWithoutValuation = some (mkRat 0 1) ∧
    (allSpent.remainingSubjectToTheCap debt at530 assessment).2 = some (mkRat 0 1) ∧
    (overSpending.remainingSubjectToTheCap debt at530 assessment).2 = none ∧
    disputed (overSpending.remainingSubjectToTheCap debt at530 assessment).1 :=
  by decide

#print axioms the_actual_estate_obligation_drops_the_personal_limit_without_supplying_the_fictitious_cap
#print axioms an_exact_compulsory_share_ceiling_excludes_the_property_regime_and_bounds_only_remaining_amounts
#print axioms an_independently_confirmed_zero_capacity_and_hypothetical_exclusion_have_distinct_legal_objects

end GermanLegalLean.Verification.IndependentPostDivorceEstate
