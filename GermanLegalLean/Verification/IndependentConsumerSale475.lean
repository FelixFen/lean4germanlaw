import GermanLegalLean.Statutes.BGB.ConsumerGoodsDelivery

namespace GermanLegalLean.Verification.IndependentConsumerSale475

open GermanLegalLean.BGB

open ConsumerGoodsDelivery
open PurchaseCureAndDeadlines (ReplacementSupply consumerNoUseValueRule)

private def actuallyDelivered : ReplacementSupply := ⟨matchMatter,"Unabhängiges Austauschgerät E51",
  exampleSale.seller,exampleSale.buyer,(dated 10 14 "Ersatzlieferung E51 zugegangen").occurrence,.yes,.notRefurbished⟩
private def falseFor (findings : List (Branch String)) (key : String) : Bool :=
  has findings key (·.guard.established false)
private def procedure : List (Branch String) := obligationToInformRules item step (some informed)
private def courtSaleItem : CureItem := {item with context.soldUnderEnforcementOrOtherJudicialMeasures := .yes}
private def noChoice : CureInformation := {informed with choiceCommunicated := .no}
private def noRepairExtension : CureInformation := {informed with oneOffTwelveMonthsOnRepairCommunicated := .no}
private def retailDate := {warranty with defect.statutory.consumerGoodsRulesApply := .yes}
private def ordinaryCommercial := {warranty with defect.statutory.consumerGoodsRulesApply := .no}

set_option maxRecDepth 24000 in
set_option maxHeartbeats 33000000 in
theorem the_consumer_information_duty_is_scoped_and_its_two_contents_are_evaluated_independently :
    has procedure "must-inform-before-cure" ∧ has procedure "must-inform-about-choice" ∧
    has procedure "must-inform-about-repair-extension" ∧
    falseFor (obligationToInformRules courtSaleItem step (some informed)) "must-inform-before-cure" ∧
    falseFor (obligationToInformRules courtSaleItem step (some informed)) "must-inform-about-choice" ∧
    falseFor (obligationToInformRules item step (some noChoice)) "choice-information-given-in-time" ∧
    has (obligationToInformRules item step (some noChoice)) "repair-extension-information-given-in-time" ∧
    has (obligationToInformRules item step (some noRepairExtension)) "choice-information-given-in-time" ∧
    falseFor (obligationToInformRules item step (some noRepairExtension)) "repair-extension-information-given-in-time" ∧
    (consumerNoUseValueRule retailDate actuallyDelivered).supported ∧
    (consumerNoUseValueRule ordinaryCommercial actuallyDelivered).guard.established false := by decide

#print axioms the_consumer_information_duty_is_scoped_and_its_two_contents_are_evaluated_independently

end GermanLegalLean.Verification.IndependentConsumerSale475
