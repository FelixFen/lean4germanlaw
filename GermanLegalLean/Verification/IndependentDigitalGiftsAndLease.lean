import GermanLegalLean.Statutes.BGB.DigitalGiftsAndLeaseCorrespondence

namespace GermanLegalLean.Verification.DigitalGiftAndRentCrossCheck

open BGB
open DigitalGiftsAndLeaseCorrespondence
open DigitalProductLeases (Review)

def january2022 : Tick := 1640995200
def oldFormation : Tick := 1640908800
def olderTarget : Tick := 1640908872

def downstream : DigitalProductScope.Product :=
  ⟨"Genossenschafts-Archiv Z6",.service {enablesAccess := .yes},.yes,.no,.noPhysicalCarrier⟩

def context : DigitalProductScope.Context := {
  contract := ⟨"Vereinbarung V32","Elif","Kulturwerk Aue",january2022,.yes,.yes,.given .yes,.given .yes,.yes⟩
  asOf := january2022 + 500000
  product := downstream
  price := .noPrice
  data := ⟨.no,.yes,.no,.yes⟩
  transition := .contractFrom2022
  linked := .independent}

def gift : Gift := ⟨context,.digitalProduct,.yes,.yes⟩
def carrier : Gift := {
  gift with
    context.product.kind := .content ⟨.yes,.yes⟩
    context.product.carrier := .carriesOnlyThisContent
    deliveredObject := .exclusiveCarrier "Reiner Datenträger U5"}
def combined : Gift := {gift with deliveredObject := .linkedThing "Leihfreies Gerät F1" .connected .yes}
def companyLease : Review := ⟨{
  context with
    contract.customer := "Archivnutzung GmbH"
    contract.customerStatus := .given .no
    price := .monetary},.directDigital,.yes⟩
def consumerLease : Review := ⟨{context with price := .monetary},.directDigital,.yes⟩
def carrierLease : Review := ⟨{carrier.context with price := .monetary},.directDigital,.yes⟩
def openIssue (g : Guard) : Bool := !(g.established || g.established false)
def inputDispute (g : Guard) : Bool := g.gaps.any (fun item => item.evidence == .disputed)

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

theorem supplied_and_promised_data_with_nonexclusive_use_have_separate_reach :
    (gift.defectsExcluded .wholeGift).established ∧
    ({gift with context.data := ⟨.yes,.no,.no,.yes⟩}.digitalRulesInstead .wholeGift).established ∧
    ({gift with context.data := ⟨.yes,.no,.yes,.no⟩}.defectsExcluded .wholeGift).established false ∧
    openIssue ({gift with context.data := ⟨.no,.yes,.unknown,.unknown⟩}.defectsExcluded .wholeGift) ∧
    openIssue ({gift with context.data := ⟨.yes,.no,.yes,.yes⟩}.defectsExcluded .wholeGift) ∧
    ({gift with context.contract.businessStatus := .given .no}.defectsExcluded .wholeGift).established false :=
  by decide

theorem carrier_type_and_linked_digital_component_have_distinct_results :
    (carrier.defectsExcluded .wholeGift).established ∧
    ({carrier with context.product.carrier := .independentFunctions}.defectsExcluded .wholeGift).established false ∧
    (combined.defectsExcluded (.digitalPart downstream.id)).established ∧
    (combined.digitalRulesInstead (.digitalPart downstream.id)).established ∧
    (combined.defectsExcluded (.otherPart "Leihfreies Gerät F1")).established false ∧
    (combined.defectsExcluded .wholeGift).established false ∧
    (combined.defectsExcluded (.digitalPart "Fremdes Digitalarchiv")).established false := by decide

theorem general_rental_correspondence_is_separate_from_consumer_carrier_and_defect_branches :
    (rentalCorresponds companyLease .yes).established ∧
    (rentalCorresponds consumerLease .yes).established ∧
    (defectRulesRemainUnderCorrespondence companyLease .yes).established ∧
    (defectRulesRemainUnderCorrespondence consumerLease .yes).established false ∧
    (carrierLease.defectRulesExcluded .wholeLease).established ∧
    (carrierLease.deliveryRulesExcluded .wholeLease).established false ∧
    (carrierLease.carrierException .wholeLease).established ∧
    openIssue (rentalCorresponds consumerLease .unknown) ∧
    (rentalCorresponds {consumerLease with qualifiesAsLease := .no} .yes).established false := by decide

def oldContext : DigitalProductScope.Context := {context with
  contract.atTime := oldFormation
  asOf := olderTarget
  transition := .earlierContract .no}
def giftEntirelyBefore2022 : Gift := {gift with context := oldContext}
def rentEntirelyBefore2022 : Review := {consumerLease with context := {oldContext with price := .monetary}}

theorem neither_new_law_changes_an_entirely_earlier_case :
    (giftEntirelyBefore2022.defectsExcluded .wholeGift).established false ∧
    (rentalCorresponds rentEntirelyBefore2022 .yes).established false ∧
    (rentEntirelyBefore2022.temporal rentalSource).established false ∧
    (defectRulesRemainUnderCorrespondence rentEntirelyBefore2022 .yes).established false := by decide

def earlyGiftWithNoModernSupply : Gift := {giftEntirelyBefore2022 with context.asOf := january2022 + 20}
def earlyGiftWithLaterSupply : Gift :=
  {earlyGiftWithNoModernSupply with context.transition := .earlierContract .yes}
def earlyRentWithNoModernSupply : Review := {rentEntirelyBefore2022 with context.asOf := january2022 + 20}
def earlyRentWithLaterSupply : Review :=
  {earlyRentWithNoModernSupply with context.transition := .earlierContract .yes}
def lateContractWithIncompatibleTransition : Review := {consumerLease with context.transition := .earlierContract .yes}

theorem the_scope_of_a_preexisting_consumer_contract_depends_on_a_modern_supply :
    (earlyGiftWithNoModernSupply.defectsExcluded .wholeGift).established false ∧
    (earlyGiftWithLaterSupply.defectsExcluded .wholeGift).established ∧
    openIssue ({earlyGiftWithNoModernSupply with context.transition := .earlierContract .unknown}.defectsExcluded .wholeGift) ∧
    (rentalCorresponds earlyRentWithNoModernSupply .yes).established false ∧
    (rentalCorresponds earlyRentWithLaterSupply .yes).established ∧
    (earlyRentWithLaterSupply.defectRulesExcluded .wholeLease).established ∧
    (defectRulesRemainUnderCorrespondence earlyRentWithLaterSupply .yes).established false := by decide

theorem an_incompatible_earlier_contract_entry_remains_a_dispute_for_both_provisions :
    openIssue (rentalCorresponds lateContractWithIncompatibleTransition .yes) ∧
    inputDispute (rentalCorresponds lateContractWithIncompatibleTransition .yes) ∧
    openIssue ({gift with context.transition := .earlierContract .yes}.defectsExcluded .wholeGift) ∧
    inputDispute ({gift with context.transition := .earlierContract .yes}.defectsExcluded .wholeGift) := by decide

def companyOldDeal : Review := {companyLease with
  context.contract.atTime := oldFormation
  context.transition := .unknown
  context.asOf := january2022}

theorem general_rental_correspondence_has_the_same_date_but_not_the_consumer_only_scope :
    (rentalCorresponds companyOldDeal .yes).established ∧
    (companyOldDeal.defectRulesExcluded .wholeLease).established false ∧
    (defectRulesRemainUnderCorrespondence companyOldDeal .yes).established ∧
    (rentalCorresponds {companyOldDeal with context.asOf := january2022 - 1} .yes).established false ∧
    (rentalCorresponds {companyLease with context.asOf := january2022} .yes).established ∧
    openIssue (rentalCorresponds companyOldDeal .unknown) := by decide

#print axioms supplied_and_promised_data_with_nonexclusive_use_have_separate_reach
#print axioms carrier_type_and_linked_digital_component_have_distinct_results
#print axioms general_rental_correspondence_is_separate_from_consumer_carrier_and_defect_branches
#print axioms neither_new_law_changes_an_entirely_earlier_case
#print axioms the_scope_of_a_preexisting_consumer_contract_depends_on_a_modern_supply
#print axioms an_incompatible_earlier_contract_entry_remains_a_dispute_for_both_provisions
#print axioms general_rental_correspondence_has_the_same_date_but_not_the_consumer_only_scope

end GermanLegalLean.Verification.DigitalGiftAndRentCrossCheck
