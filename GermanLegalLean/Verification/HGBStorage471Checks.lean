import GermanLegalLean.Statutes.HGB.StorageGoodsPreservationCases

namespace GermanLegalLean.HGB.Verification

open StorageGoodsPreservation
open StorageGoodsPreservation.Examples

theorem pooled_maintenance_does_not_remove_the_depositors_access :
    pooling.warehouseMustAct.established ∧ ownMaintenance.mustBeAllowed.established ∧
    keepingSeparate.warehouseMayAct.established ∧ keepingSeparate.warehouseMustAct.established false ∧
    afterHours.mustBeAllowed.established false := by decide

theorem warehouse_damage_alone_can_trigger_directions_but_paper_changes_recipient :
    (inquiry.complies fireRisk).established ∧ (inquiry.complies withPaper).established false ∧
    (knownHolderInquiry.complies withPaper).established ∧
    (knownHolderInquiry.complies legitimacyOpen).established false = false := by decide

theorem urgent_perishable_sale_may_omit_warning_but_keeps_other_notice_duties :
    (perishableEmergency.complies withPaper knownHolderInquiry).established ∧
    (({ perishableEmergency with completion := { confirmation with recipient := contract.depositor } } : Sale).complies
      withPaper knownHolderInquiry).established false ∧
    (perishableWithoutUrgency.complies withPaper knownHolderInquiry).established false := by decide

#print axioms pooled_maintenance_does_not_remove_the_depositors_access
#print axioms warehouse_damage_alone_can_trigger_directions_but_paper_changes_recipient
#print axioms urgent_perishable_sale_may_omit_warning_but_keeps_other_notice_duties

end GermanLegalLean.HGB.Verification
