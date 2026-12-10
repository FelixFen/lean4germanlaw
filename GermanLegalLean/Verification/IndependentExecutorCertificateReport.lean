import GermanLegalLean.Verification.IndependentExecutorCertificate

namespace GermanLegalLean.Verification.IndependentExecutorCertificateReport

open GermanLegalLean GermanLegalLean.BGB
open ExecutorCertificates (expirySource)
open GermanLegalLean.Verification.IndependentExecutorCertificate (certificate officeAtApplication endedCertificate relianceFor)

set_option maxRecDepth 4096
set_option maxHeartbeats 1300000

def evidenceFromExpiry (basis : Basis) (endingAt : Tick) (expected : Bool) : Bool :=
  let branch := (relianceFor (endedCertificate certificate officeAtApplication.ref endingAt)).finding
  branch.guard.established expected && (branch.guard.witnesses expected).any (fun p =>
    p.sources.contains expirySource && p.basis == basis && p.evidence == (if expected then .yes else .no))

theorem elapsed_office_time_is_a_sourced_comparison_at_both_transaction_times :
    evidenceFromExpiry .comparison 410 false = true ∧
    evidenceFromExpiry .comparison 429 true = true ∧
    evidenceFromExpiry .casePremise 410 false = false := by decide +kernel

#print axioms elapsed_office_time_is_a_sourced_comparison_at_both_transaction_times

end GermanLegalLean.Verification.IndependentExecutorCertificateReport
