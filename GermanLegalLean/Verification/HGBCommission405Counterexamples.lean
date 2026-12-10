import GermanLegalLean.Statutes.HGB.Commission405Cases

namespace GermanLegalLean.HGB.Verification

open Commission405.Examples

theorem section_405_cutoff_is_dispatch_submission_even_for_an_explicit_notice :
    (revocation.cutsOffSelfEntry express).established ∧
    (lateRevocation.cutsOffSelfEntry express).established false ∧
    express.indicatesThirdPartyTransaction.established false := by decide

theorem section_405_communication_of_other_person_cannot_cut_off_self_entry :
    let wrongActor := { revocation with declaredBy := "Unbeteiligte GmbH" }
    (wrongActor.cutsOffSelfEntry notice).established false := by decide

#print axioms section_405_cutoff_is_dispatch_submission_even_for_an_explicit_notice
#print axioms section_405_communication_of_other_person_cannot_cut_off_self_entry

end GermanLegalLean.HGB.Verification
