import GermanLegalLean.Statutes.HGB.WarehouseReceiptTraditionCases

namespace GermanLegalLean.HGB.Verification

open WarehouseReceiptTradition WarehouseReceiptTradition.Examples

theorem section_475g_later_possession_does_not_substitute_for_earlier_possession :
    initial.firstEquivalent.established ∧
    ({ initial with possession := indirect }).firstEquivalent.established false ∧
    subsequent.transferEquivalent.established ∧ earlierPossession.transferEquivalent.established false := by decide

theorem section_475g_paper_transfer_does_not_replace_the_right_goods :
    ({ subsequent with possession := { indirect with goods := "anderes Gut" } }).transferEquivalent.established false ∧
    ({ subsequent with possession := { indirect with mode := .none } }).transferEquivalent.established false ∧
    !(unclearPossession.transferEquivalent.established || unclearPossession.transferEquivalent.established false) := by decide

#print axioms section_475g_later_possession_does_not_substitute_for_earlier_possession
#print axioms section_475g_paper_transfer_does_not_replace_the_right_goods

end GermanLegalLean.HGB.Verification
