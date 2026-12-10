import GermanLegalLean.Verification.IndependentInheritanceUnworthinessGrounds

namespace GermanLegalLean.Verification.IndependentInheritanceUnworthinessGroundsExtra

open GermanLegalLean.BGB

open GermanLegalLean.Verification.IndependentInheritanceUnworthinessGrounds
open InheritanceUnworthinessGrounds

set_option maxRecDepth 18000
set_option maxHeartbeats 65000000

theorem an_explicitly_conflicting_late_loss_id_prevents_the_qualification :
    let alleged := actualEvidence (.actual (occurrence ordinary.occurrence.name 700) .yes)
    let r := dossier caused (some alleged)
    disputed r.exception && openGuard r.qualified := by
  decide +kernel

theorem a_known_but_unidentified_legal_loss_leaves_the_exception_open :
    let actualWithoutIdentity := actualEvidence (.actual (occurrence "" 460) .yes)
    let r := dossier caused (some actualWithoutIdentity)
    openGuard r.exception && openGuard r.qualified := by
  decide +kernel

theorem a_known_but_unidentified_counterfactual_legal_cause_leaves_the_exception_open :
    let revocation : Ground := .influenced ordinary {plan with kind := .revoke, means := .threat .yes}
    let e := {
      noLoss ordinary with
      mode := .hypotheticalLoss
      consequence := .counterfactual "" 515 .yes}
    let r := dossier revocation (some e)
    openGuard r.exception && openGuard r.qualified := by
  decide +kernel

#print axioms an_explicitly_conflicting_late_loss_id_prevents_the_qualification
#print axioms a_known_but_unidentified_legal_loss_leaves_the_exception_open
#print axioms a_known_but_unidentified_counterfactual_legal_cause_leaves_the_exception_open

end GermanLegalLean.Verification.IndependentInheritanceUnworthinessGroundsExtra
