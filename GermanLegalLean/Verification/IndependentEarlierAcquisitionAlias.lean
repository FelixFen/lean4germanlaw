import GermanLegalLean.Statutes.BGB.InheritanceSaleCorrespondingEffects
import GermanLegalLean.Verification.IndependentInheritanceSaleCreditor
import GermanLegalLean.Verification.IndependentInheritanceSaleAnalogy

namespace GermanLegalLean.Verification.IndependentEarlierAcquisitionAlias

open GermanLegalLean GermanLegalLean.BGB
open InheritanceSaleCorrespondingEffects (Basis)
open InheritanceSaleInternalAccounts (AppliedPayment InteriorDebt)
open InheritanceSaleCreditorProtection (NotificationReview)
open GermanLegalLean.Verification.IndependentInheritanceSaleAnalogy (resale)
open GermanLegalLean.Verification.IndependentInheritanceSaleInternalAccounts (normal oldPayment)
open GermanLegalLean.Verification.IndependentInheritanceSaleCreditor (buyerNotice review)
open GermanLegalLean.Verification.IndependentInheritanceSale (event)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private def current : InheritanceSaleCorrespondingEffects.Basis := ⟨resale,[]⟩
private def acquisitionId : String := match resale.transfer.contract.title with
  | .acquiredUnderEarlierAgreement act _ _ => act.name
  | _ => "Fehlende einschlägige Ersterwerbskennung"
private def wrongTimeNotice : InheritanceSaleCreditorProtection.Notice := {buyerNotice with
  delivery := event acquisitionId 318}
private def wrongTimePayment : AppliedPayment := {oldPayment with payment := event acquisitionId 260}
private def accountForPayment : InteriorDebt := {normal with ledger.payments := [wrongTimePayment]}

theorem identifier_of_proved_first_acquisition_cannot_be_reused_at_distinct_confirmed_times :
    resale.resale.established = true ∧
    (current.noticeSubstitution {review with buyerNotice := some wrongTimeNotice}).established = false ∧
    (current.noticeSubstitution {review with buyerNotice := some wrongTimeNotice}).gaps.any (·.evidence == .disputed) = true ∧
    (current.sellerReimbursement accountForPayment wrongTimePayment).established = false ∧
    (current.sellerReimbursement accountForPayment wrongTimePayment).gaps.any (·.evidence == .disputed) = true := by decide +kernel

#print axioms identifier_of_proved_first_acquisition_cannot_be_reused_at_distinct_confirmed_times

end GermanLegalLean.Verification.IndependentEarlierAcquisitionAlias
