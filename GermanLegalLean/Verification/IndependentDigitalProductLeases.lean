import GermanLegalLean.Statutes.BGB.DigitalProductLeases

namespace GermanLegalLean.BGB.IndependentDigital578b

open AvoidanceGrounds (Moment)
open ConsumerContractScope (RoleEvidence)
open DigitalProductLeases
open ResidentialFixedTerm (Message)
open Std.Time

set_option maxRecDepth 50000
set_option maxHeartbeats 15000000

private def on (year : Year.Offset) (month : Month.Ordinal) (day : Day.Ordinal)
    (sec : Fin 86400 := 0) : Moment := ⟨PlainDate.ofYearMonthDayClip year month day,sec⟩
private def tick (m : Moment) : Tick := m.tick?.getD 0
private def asOf := tick (on 2033 12 22)
private def retail := "Stadtmedien Bonn GmbH"
private def renter := "Tobias Karaca"
private def product := "Wortarchiv P37"
private def context : DigitalProductScope.Context := {
  contract := ⟨"Verbrauchermiete P-37",renter,retail,tick (on 2033 2 4),.yes,.yes,.given .yes,.given .yes,.yes⟩
  asOf := asOf
  product := {
    id := product
    kind := .content ⟨.yes,.yes⟩
    objectOfPromisedSupplyByTrader := .yes
    carrier := .noPhysicalCarrier }
  transition := .contractFrom2022 }
private def ordinary : Review := ⟨context,.directDigital,.yes⟩
private def disc := {ordinary with context.product.carrier := .carriesOnlyThisContent}
private def hardware := {ordinary with
  context.product.carrier := .independentFunctions
  rental := .linkedThing "Audiogerät S88" .contained .yes}
private def historical := {ordinary with
  context.contract.atTime := tick (on 2021 10 1)
  context.transition := .earlierContract .yes}
private def part := Component.digitalPart product
private def endNotice (r : Review) (reason : EndingGround) (when : Moment) : Ending :=
  let arrived := tick when
  let made := arrived - 90
  let c := r.context.contract
  let id := "Erklärung zur Beendigung B78"
  ⟨c.id,c.atTime,r.context.product.id,
    ⟨r.declarationKey,c.atTime,⟨id,made,.yes⟩,c.customer,c.business,.occurred when,
      some (.assessed ⟨id,c.business,⟨made,arrived,.yes,.yes⟩,.yes⟩)⟩,reason,.yes,.yes⟩
private def dealer : SupplierAgreement :=
  ⟨"Vertriebsvertrag C97",⟨"Vertriebsvertrag C97",tick (on 2033 1 16),.yes⟩,
    "Südarchiv GmbH",retail,product,context.contract.id,.given .yes,.given .yes,.yes,.yes,.yes⟩
private def repair : CureExpense :=
  ⟨dealer.id,context.contract.id,product,retail,"Aufwand zur Wiederherstellung des Archivs E161",
    ⟨"Reparaturaufwand eingetreten E161",tick (on 2033 6 30),.yes⟩,.yes⟩
private def unresolved (g : Guard) := !g.established && !g.established false

theorem only_the_contents_carrier_excepts_the_missing_delivery_branch :
    (ordinary.deliveryRulesExcluded .wholeLease).established ∧
    (disc.carrierException .wholeLease).established ∧
    (disc.deliveryRulesExcluded .wholeLease).established false ∧
    (disc.defectRulesExcluded .wholeLease).established ∧
    (hardware.deliveryRulesExcluded part).established ∧
    (hardware.carrierException part).established false ∧
    (hardware.defectRulesExcluded (.physicalOrOtherPart "Audiogerät S88")).established false ∧
    unresolved ({ordinary with context.product.carrier := .unknown}.deliveryRulesExcluded .wholeLease) ∧
    ({disc with context.product.kind := .service {enablesStorage := .yes}}.carrierException .wholeLease).established false :=
  by decide

theorem consumer_status_and_the_exact_signed_exercise_each_matter :
    let transaction : CivilIdentity.TransactionFacts :=
      ⟨renter,asOf,⟨context.contract.id,context.contract.atTime,.yes⟩,.juridicalPerson,.yes,.no,.yes,.yes⟩
    let legalPerson := {ordinary with context.contract.customerStatus := .assessed transaction}
    let defect := endNotice ordinary (.defect .yes) (on 2033 4 9)
    (legalPerson.defectRulesExcluded .wholeLease).established false ∧
    (defect.effective ordinary .wholeLease).established ∧
    ({defect with declaration.recipient := "Unbeteiligtes Unternehmen"}.effective ordinary .wholeLease).established false ∧
    ({defect with ground := .other}.effective ordinary .wholeLease).established false ∧
    ((endNotice disc (.nonDelivery .yes) (on 2033 4 9)).effective disc .wholeLease).established false ∧
    ((endNotice disc (.defect .yes) (on 2033 4 9)).effective disc .wholeLease).established ∧
    ((endNotice historical (.defect .yes) (on 2022 2 3)).effective historical .wholeLease).established ∧
    ((endNotice historical (.change .yes) (on 2022 2 3)).effective historical .wholeLease).established false :=
  by decide

theorem supplier_recourse_follows_the_concrete_expense_and_contract_between_traders :
    (repair.digitalRecourseInstead ordinary dealer).established ∧
    ({repair with burdenUnder327lForThisExpense := .no}.leaseRecourseExcluded ordinary dealer).established false ∧
    ({repair with product := "Andere Bereitstellung"}.digitalRecourseInstead ordinary dealer).established false ∧
    (repair.digitalRecourseInstead ordinary {dealer with providerRole := .given .no}).established false ∧
    (repair.digitalRecourseInstead ordinary {dealer with formed.atTime := tick (on 2021 12 3)}).established false :=
  by decide

theorem the_digital_ending_cannot_operate_before_the_regime_on_an_older_contract :
    ((endNotice historical (.defect .yes) (on 2021 11 9)).effective historical .wholeLease).established = false ∧
    ((endNotice historical (.defect .yes) (on 2022 1 1)).effective historical .wholeLease).established := by decide

theorem new_contract_date_does_not_hide_an_inconsistent_transition_record :
    let earlier := {ordinary with context.transition := .earlierContract .yes}.defectRulesExcluded .wholeLease
    let disputed := {ordinary with context.transition := .disputed}.defectRulesExcluded .wholeLease
    unresolved earlier ∧ earlier.gaps.any (·.evidence == .disputed) ∧
    unresolved disputed ∧ disputed.gaps.any (·.evidence == .disputed) ∧
    ({ordinary with context.transition := .unknown}.defectRulesExcluded .wholeLease).established := by decide

#print axioms only_the_contents_carrier_excepts_the_missing_delivery_branch
#print axioms consumer_status_and_the_exact_signed_exercise_each_matter
#print axioms supplier_recourse_follows_the_concrete_expense_and_contract_between_traders
#print axioms the_digital_ending_cannot_operate_before_the_regime_on_an_older_contract
#print axioms new_contract_date_does_not_hide_an_inconsistent_transition_record

end GermanLegalLean.BGB.IndependentDigital578b
