import GermanLegalLean.Statutes.BGB.PartnershipMemberExitCases

namespace GermanLegalLean.Verification.IndependentPartnershipMemberExit

open BGB.PartnershipMemberExit
open BGB.PartnershipMemberExitCases (legalReview expulsion notified)
open BGB.PartnershipMembershipTerminationCases.Fixtures

set_option maxRecDepth 19000
set_option maxHeartbeats 2200000

theorem dissolution_clause_and_personal_insolvency_require_the_exact_membership :
    let opening : PersonalInsolvency := ⟨membership ada,"Verfahren XY 12",.personalAssets ada,event "Eröffnungsbeschluss XY 12" 165,.yes⟩
    let ordinary := legalReview (.insolvency opening) 165 .no
    let actualDissolution := legalReview (.insolvency opening) 165 .yes
    let foreignDissolution := {ordinary with dissolution := some ⟨membership bilal,.insolvency,opening.opening.name,165,"Sachfremde Auflösungsklausel",.yes⟩}
    let companyInsolvency := legalReview (.insolvency {opening with party := .partnershipAssets ref}) 165 .no
    (ordinary.endedAt matter).map (·.atTime) = some 165 ∧
    (actualDissolution.departs matter).established false = true ∧
    (actualDissolution.contractDissolutionDisplaces matter).established = true ∧
    (foreignDissolution.departs matter).established = false ∧ (foreignDissolution.departs matter).established false = false ∧
    (companyInsolvency.departs matter).established false = true := by decide +kernel

theorem one_remaining_member_can_vote_but_effect_requires_notice_to_the_correct_person_after_the_vote :
    let stranger := {notified with notified := chen}
    let premature := {notified with notifiedAt := event "Behauptete Mitteilung vor Beschluss" 249}
    let finished := legalReview (.expulsion expulsion (some notified)) notified.notifiedAt.atTime .no
    (expulsion.singleOtherNoBarrier matter).established = true ∧
    (finished.endedAt matter).map (·.atTime) = some 285 ∧
    (stranger.communicates expulsion matter).established false = true ∧
    (premature.communicates expulsion matter).established false = true := by decide +kernel

end GermanLegalLean.Verification.IndependentPartnershipMemberExit

#print axioms GermanLegalLean.Verification.IndependentPartnershipMemberExit.dissolution_clause_and_personal_insolvency_require_the_exact_membership
#print axioms GermanLegalLean.Verification.IndependentPartnershipMemberExit.one_remaining_member_can_vote_but_effect_requires_notice_to_the_correct_person_after_the_vote
