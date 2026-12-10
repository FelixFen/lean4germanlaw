import GermanLegalLean.Statutes.HGB.CommercialAgencyOfferCases

namespace GermanLegalLean.HGB.Verification

open CommercialAgencyOffer.Examples

set_option maxHeartbeats 600000

theorem section_362_invitation_for_a_third_service_cannot_replace_the_required_relationship :
    let other := { invited with
      priorSolicitation := .documented { solicitation with businessService := "Vermietung im eigenen Namen" } }
    (other.acceptedBySilence .absent .yes).established false := by decide

theorem section_362_timely_rejection_leaves_safe_covered_preservation_in_place :
    (invited.acceptedBySilence timelyRefusal .yes).established false ∧
    (invited.preservationRequired preservation).established ∧
    (invited.preservationRequired { preservation with withoutDisadvantage := .no }).established false := by decide

theorem section_362_uncertain_promptness_of_the_reply_leaves_silence_unresolved :
    let reply : CommercialAgencyOffer.Reply :=
      .conveyed relationship.id relationship.applicant (.occurred ⟨date("2026-03-10"),7⟩) .yes .disputed
    let finding := relationship.acceptedBySilence reply .yes
    !(finding.established || finding.established false) := by decide

#print axioms section_362_invitation_for_a_third_service_cannot_replace_the_required_relationship
#print axioms section_362_timely_rejection_leaves_safe_covered_preservation_in_place
#print axioms section_362_uncertain_promptness_of_the_reply_leaves_silence_unresolved

end GermanLegalLean.HGB.Verification
