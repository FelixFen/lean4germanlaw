import GermanLegalLean.Statutes.HGB.InterEmployerHiringRestraintsCases

namespace GermanLegalLean.HGB.Verification

open InterEmployerHiringRestraints InterEmployerHiringRestraints.Examples

set_option maxHeartbeats 850000
set_option maxRecDepth 8192

theorem employee_75f_contractual_penalty_only_when_based_on_restraint :
    noPoach.proceduralBar.established ∧ otherBasis.proceduralBar.established false := by decide

#print axioms employee_75f_contractual_penalty_only_when_based_on_restraint

theorem employee_75f_scope_and_aftereffect_are_separate :
    ancillaryProtection.proceduralBar.established false ∧ ancillaryProtection.ordinaryAncillaryTermExceeded.established ∧
    !(disputedExtension.ordinaryAncillaryTermExceeded.established || disputedExtension.ordinaryAncillaryTermExceeded.established false) := by decide

#print axioms employee_75f_scope_and_aftereffect_are_separate

end GermanLegalLean.HGB.Verification
