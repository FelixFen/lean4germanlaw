import GermanLegalLean.Statutes.BGB.TortBuildingLiability

namespace GermanLegalLean.Verification.IndependentBuildingLiability

open GermanLegalLean.BGB

open TortBuildingLiability
open PerformanceBreach (Occurrence)

private def key : StructureKey := ⟨"Ablösung BV5", "Grundstück PM4", "Angebautes Werk U7", "Liana", "Autodach S1"⟩
private def failure : Occurrence := ⟨"Ablösung der befestigten Vordachplatte",100,.yes⟩
private def loss : Occurrence := ⟨"Belegte Beschädigung des Autodachs",101,.yes⟩
private def roofDamage : BuildingDamage := ⟨key,.separation "Vordachplatte",.propertyDamage,failure,loss,.yes,.yes,.no,.yes,.yes⟩
private def land : LandPossessor := ⟨⟨key,"Elisa",100,.yes⟩,.yes,.no⟩
private def keeper : BuildingUnderRight := ⟨⟨key,"Ronja",100,.yes⟩,"Erbbaurecht R77",.yes,.yes,.no⟩
private def baselessCandidate := {keeper with heldThisBuildingInExerciseOfThisRight := .no}
private def damageToKeeper := {roofDamage with scope.injuredPerson := keeper.position.holder}
private def landOnDamageToKeeper := {land with position.scope := damageToKeeper.scope}
private def keeperAsInjured := {keeper with position.scope := damageToKeeper.scope}
private def openIssue (g : Guard) : Bool := !g.established && !g.established false
private def defectUnclear := {roofDamage with defectOfConstructionCausedFailure := .no,deficientMaintenanceCausedFailure := .unknown}
private def ofFile (positions : List BuildingUnderRight) (complete : Evidence) :=
  SubstituteRecord.checked key 100 positions complete
private def noSubstitute : SubstituteRecord := ofFile [] .yes
private def afterExpiry := {roofDamage with failed.atTime := 101, damage.atTime := 102}
private def former : FormerPossessor := ⟨key,"Dora",⟨"Besitzaufgabe",25,.yes⟩,.landAsIfOwner .yes,.found 100,.unknown,.no,.checked key 100 [] .yes⟩
private def successor (assessment : Tick) (couldAvert : Evidence) : SuccessorOpportunity :=
  ⟨key,"Zweiter Besitzer",⟨"Besitzerwechsel für genau das betroffene Werk",30,.yes⟩,assessment,.yes,.yes,couldAvert⟩
private def trace (positions : List SuccessorOpportunity) (complete : Evidence) : LaterPossessor :=
  .checked key 100 positions complete
private def hasDisputedFact (g : Guard) : Bool := g.gaps.any (·.evidence == Evidence.disputed)

private def contracted : BuildingMaintenance :=
  ⟨⟨key,"Marin",100,.yes⟩,.undertakenForThePossessor (.land land) ⟨"Übernahme A90",74,.yes⟩,.yes,.no⟩
private def differentPrincipal :=
  {contracted with title := .undertakenForThePossessor (.land {land with position.holder := "Kioskmieter", possessedTheParcelAsIfItWereTheirOwn := .no}) ⟨"Übernahme A90",74,.yes⟩}
private def propertyBased := {contracted with title := .dutyUnderOwnRightOfUse "Nutzungsrecht N81"}

theorem regular_current_and_prior_possession_apply_only_for_the_identified_defect_and_time :
    (land.compensation roofDamage noSubstitute 140).established ∧
    (land.compensation roofDamage (ofFile [keeper] .yes) 140).established false ∧
    (keeper.compensation roofDamage 140).established ∧
    openIssue (land.compensation defectUnclear noSubstitute 140) ∧
    (former.compensation roofDamage 140).established ∧
    (former.compensation afterExpiry 140).established false ∧
    ({former with dueCareDuringPossession := .yes}.compensation roofDamage 140).established false ∧
    ({former with laterPossessor := trace [successor 100 .yes] .unknown}.compensation roofDamage 140).established false ∧
    openIssue ({former with laterPossessor := .unknown}.compensation roofDamage 140) :=
  by decide

theorem one_unsuccessful_candidate_without_a_complete_review_does_not_establish_landowner_liability :
    openIssue (land.compensation roofDamage (ofFile [baselessCandidate] .unknown) 140) ∧
    (land.compensation roofDamage (ofFile [baselessCandidate] .yes) 140).established ∧
    openIssue (land.compensation roofDamage .unknown 140) := by decide

theorem allocation_to_the_rightful_building_possessor_is_separate_from_the_prohibition_of_a_claim_against_oneself :
    (keeperAsInjured.substitutes damageToKeeper).established ∧
    (keeperAsInjured.compensation damageToKeeper 140).established false ∧
    (landOnDamageToKeeper.compensation damageToKeeper (.checked damageToKeeper.scope 100 [keeperAsInjured] .unknown) 140).established false := by decide

theorem the_undertaking_needs_a_qualified_possessor_or_its_own_independent_basis :
    (contracted.compensation roofDamage 140).established ∧
    (differentPrincipal.compensation roofDamage 140).established false ∧
    (propertyBased.compensation roofDamage 140).established := by decide

theorem a_concrete_earlier_successor_opportunity_has_priority_over_an_unrelated_negative_review :
    openIssue ({former with laterPossessor := trace [successor 100 .no] .unknown}.compensation roofDamage 140) ∧
    ({former with laterPossessor := trace [successor 100 .no] .yes}.compensation roofDamage 140).established ∧
    ({former with laterPossessor := trace [successor 60 .yes,successor 100 .no] .unknown}.compensation roofDamage 140).established false ∧
    ({former with laterPossessor := trace [successor 110 .yes] .yes}.compensation roofDamage 140).established ∧
    hasDisputedFact ({former with laterPossessor := trace [successor 60 .yes,successor 60 .no] .yes}.compensation roofDamage 140) := by decide

theorem conflicting_evidence_for_the_same_building_position_prevents_confirmed_substitution :
    openIssue ((ofFile [baselessCandidate,keeper] .yes).applies roofDamage) ∧
    hasDisputedFact ((ofFile [keeper,baselessCandidate] .yes).applies roofDamage) ∧
    ((ofFile [keeper,baselessCandidate,{keeper with position.holder := "Andere bestätigte eigenständige Rechtsposition",right := "Recht 94/BI9"}] .yes).applies roofDamage).established := by decide

#print axioms a_concrete_earlier_successor_opportunity_has_priority_over_an_unrelated_negative_review
#print axioms conflicting_evidence_for_the_same_building_position_prevents_confirmed_substitution
#print axioms regular_current_and_prior_possession_apply_only_for_the_identified_defect_and_time
#print axioms one_unsuccessful_candidate_without_a_complete_review_does_not_establish_landowner_liability
#print axioms allocation_to_the_rightful_building_possessor_is_separate_from_the_prohibition_of_a_claim_against_oneself
#print axioms the_undertaking_needs_a_qualified_possessor_or_its_own_independent_basis

end GermanLegalLean.Verification.IndependentBuildingLiability
