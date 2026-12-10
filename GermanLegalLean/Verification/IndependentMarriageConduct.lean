import GermanLegalLean.Statutes.BGB.MarriageConduct

namespace GermanLegalLean.BGB.IndependentMarriageConduct

open MarriageConduct

def spouses : MarriageImpediments.Key := ⟨"Ehe 2109", "Mara Ort", "Ira Ort"⟩
def marriage : LivingMarriage := ⟨⟨spouses, 4, 140, .yes, .yes⟩, 55, .yes, .yes⟩
def supply : Transaction :=
  ⟨spouses, "Lebensmittel aus Laden N", spouses.first, spouses.second, "Laden N", 55, .yes, .no, .yes, .no⟩
def purchase : TransactionReview := ⟨supply, .noneThroughTransaction .yes, none⟩
def exclusion : Restriction := ⟨spouses, "Erklärung B4", spouses.second, spouses.first, .known 19, .limited, .yes⟩
def stillOperative : RestrictionAtTransaction := ⟨exclusion, supply.id, .yes, .noneThroughTransaction .yes⟩

def noKnowledge : ThirdPartyReview :=
  ⟨spouses, supply.id, exclusion.id, supply.thirdParty, 55, .no, .no⟩
def aware : ThirdPartyReview := {noKnowledge with knewOfRestriction := .yes}
def grosslyUnaware : ThirdPartyReview := {noKnowledge with absenceOfKnowledgeDueToGrossNegligence := .yes}
def pendingReview : RelianceSetting := .finalJudgment "Urteil U18" (.known 73) (.known 106) .yes
def challenged : TransactionReview := {purchase with restriction := .reviewed stillOperative}
def demand : RestorationDemand := ⟨spouses, "Nachricht M6", spouses.first, spouses.second, 55, .yes, .no, .no⟩
def job : EmploymentReview := ⟨spouses, spouses.second, "Berufswahl", 55, .yes⟩
def household : HouseholdDelegation := ⟨spouses, spouses.first, 55, "Haushalt H1", .no⟩
def request : RemovalApplication :=
  ⟨spouses, exclusion.id, "Geschäftszeichen C9", "Familiengericht M", spouses.first, .known 27, .yes, .no⟩

def openQuestion (g : Guard) : Bool := !g.established && !g.established false

def supported (id : String) (rules : List (Branch String)) : Bool :=
  rules.any (fun branch => branch.id == id && branch.supported)

set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem community_responsibility_and_exception_address_different_legal_questions :
    let demandsAbusively := {demand with demandAbusesRight := .yes, marriageHasBrokenDown := .unknown}
    let breakdown := {demand with demandAbusesRight := .unknown, marriageHasBrokenDown := .yes}
    supported "marriage-concluded-for-life" (marriage.personalRules spouses.first) ∧
    supported "spouse-owes-marital-community" (marriage.personalRules spouses.second) ∧
    supported "spouse-bears-responsibility-for-other-spouse" (marriage.personalRules spouses.first) ∧
    (demandsAbusively.exception marriage).established ∧ (breakdown.exception marriage).established ∧
    (demand.exception marriage).established false ∧
    openQuestion ({demand with demandAbusesRight := .unknown}.exception marriage) ∧
    !supported "spouse-owes-marital-community"
      ({marriage with marriageSubsistsAtRelevantTime := .no}.personalRules spouses.first) := by decide

theorem household_transfer_and_employment_are_independent_of_spousal_permissions :
    (household.leads marriage).established false ∧
    ({household with managementEntrustedToThisSpouse := .yes}.leads marriage).established ∧
    supported "household-arrangements-require-agreement" (marriage.personalRules spouses.first) ∧
    supported "spouse-may-work" (marriage.personalRules spouses.first) ∧
    supported "spouse-may-work" (marriage.personalRules spouses.second) ∧
    (job.considerationOwed marriage).established ∧
    openQuestion ({job with actualChoiceOrExercise := .unknown}.considerationOwed marriage) ∧
    ({job with worker := "Nachbar N"}.considerationOwed marriage).established false := by decide

theorem family_need_formation_separation_and_exception_decide_distinct_effects :
    (purchase.jointEffects marriage).established ∧
    ({purchase with transaction.reasonableFamilyNeed := .no}.jointEffects marriage).established false ∧
    openQuestion ({purchase with transaction.reasonableFamilyNeed := .unknown}.jointEffects marriage) ∧
    ({purchase with transaction.circumstancesExcludeJointEffects := .yes}.jointEffects marriage).established false ∧
    ({purchase with transaction.concluded := .no}.jointEffects marriage).established false ∧
    ({purchase with transaction.spousesLiveApart := .yes}.jointEffects marriage).established false ∧
    ({supply with spousesLiveApart := .yes}.separationRule marriage).supported ∧
    openQuestion ({purchase with transaction.spousesLiveApart := .unknown}.jointEffects marriage) := by decide

theorem third_party_may_rely_on_the_unopposable_internal_restriction :
    let protectedContract := {challenged with thirdPartyAtTransaction := some noKnowledge}
    let knownAtContract := {challenged with thirdPartyAtTransaction := some aware}
    let negligent := {challenged with thirdPartyAtTransaction := some grosslyUnaware}
    let laterKnowledge := {challenged with thirdPartyAtTransaction := some {aware with atTime := 59}}
    (stillOperative.active supply marriage).established ∧
    (protectedContract.jointEffects marriage).established ∧
    !supported "spouse-may-act-for-family-needs" (protectedContract.rules marriage) ∧
    (knownAtContract.jointEffects marriage).established false ∧
    (negligent.jointEffects marriage).established false ∧
    openQuestion (laterKnowledge.jointEffects marriage) := by decide

theorem the_judgment_references_knowledge_at_pendency :
    let awareAtPendency := {aware with atTime := 73}
    let unawareAtPendency := {noKnowledge with atTime := 73}
    let awareAtJudgment := {aware with atTime := 106}
    (challenged.judgmentRule marriage pendingReview (some awareAtPendency)).supported ∧
    (challenged.judgmentRule marriage pendingReview (some unawareAtPendency)).guard.established false ∧
    openQuestion (challenged.judgmentRule marriage pendingReview (some awareAtJudgment)).guard ∧
    openQuestion (challenged.judgmentRule marriage pendingReview (some aware)).guard := by decide

theorem court_duty_and_removal_effect_need_different_evidence :
    let beforeSale : EffectiveRemoval := ⟨spouses, exclusion.id, .known 47, .yes⟩
    let afterSale : EffectiveRemoval := ⟨spouses, exclusion.id, .known 72, .yes⟩
    let provedLift := {challenged with restriction := .reviewed {stillOperative with removal := .removed beforeSale}}
    let laterLift := {challenged with restriction := .reviewed {stillOperative with removal := .removed afterSale}}
    (request.requiresRemoval exclusion marriage).established ∧
    ({request with sufficientGroundForRestriction := .yes}.requiresRemoval exclusion marriage).established false ∧
    openQuestion ({request with sufficientGroundForRestriction := .unknown}.requiresRemoval exclusion marriage) ∧
    ({challenged with thirdPartyAtTransaction := some aware}.jointEffects marriage).established false ∧
    ({provedLift with thirdPartyAtTransaction := some aware}.jointEffects marriage).established ∧
    ({laterLift with thirdPartyAtTransaction := some aware}.jointEffects marriage).established false := by decide

theorem contradictory_third_party_inputs_do_not_establish_an_opposable_restriction :
    let both := {aware with absenceOfKnowledgeDueToGrossNegligence := .yes}
    let g := both.knows .transaction exclusion supply marriage
    openQuestion g ∧ g.gaps.any (fun premise => premise.evidence == .disputed) ∧
    openQuestion ({challenged with thirdPartyAtTransaction := some both}.jointEffects marriage) ∧
    ({aware with absenceOfKnowledgeDueToGrossNegligence := .unknown}.knows .transaction exclusion supply marriage).established := by decide

#print axioms community_responsibility_and_exception_address_different_legal_questions
#print axioms household_transfer_and_employment_are_independent_of_spousal_permissions
#print axioms family_need_formation_separation_and_exception_decide_distinct_effects
#print axioms third_party_may_rely_on_the_unopposable_internal_restriction
#print axioms the_judgment_references_knowledge_at_pendency
#print axioms court_duty_and_removal_effect_need_different_evidence
#print axioms contradictory_third_party_inputs_do_not_establish_an_opposable_restriction

end GermanLegalLean.BGB.IndependentMarriageConduct
