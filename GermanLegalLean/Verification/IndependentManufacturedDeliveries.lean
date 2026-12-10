import GermanLegalLean.Statutes.BGB.ManufacturedDeliveries

open GermanLegalLean GermanLegalLean.BGB
open ManufacturedDeliveries
open PurchaseRiskAndCosts (Event RiskCase Handover BuyerDefault Dispatch TransferTime)
open PurchaseObligationsAndLegalDefects (Sale)
open PurchaseDefectRemediesAndLimitation (DefectCase StatutoryScope)
open PurchasePriceReductionAndWarranties (BuyerKnowledge)
open PurchaseCureAndDeadlines (Matter)
open ConsumerContractScope (Contract)
open DigitalProductScope (Duty Delivery)
open PerformanceBreach (Occurrence)
open Std.Time

namespace GermanLegalLean.Independent.ManufacturedDeliveries

private def date (d : Day.Ordinal) (t : Fin 86400 := 0) : AvoidanceGrounds.Moment :=
  ⟨PlainDate.ofYearMonthDayClip 2032 8 d,t⟩
private def time (d : Day.Ordinal) (t : Fin 86400 := 0) : Tick := (date d t).tick?.getD 0
private def contract : Contract :=
  ⟨"Mandat W82","Mara Fell","Betrieb Feld",time 3,.yes,.yes,.given .no,.given .yes,.yes⟩
private def classification : Objects.Classification := {
  subject := "Gefertigtes Werkzeug K82", kind := .corporeal, excludedByAnotherClassificationRule := .no,
  movable := .yes, usuallyDefinedByCountMeasureOrWeight := .no}
private def tool : Thing := ⟨classification,.none⟩
private def buy : Agreement := ⟨contract,time 30,tool.id,.deliverProduced tool,.yes,.no,.nonAuction⟩
private def consumerBuy : Agreement := {buy with contract.customerStatus := .given .yes}
private def consumerContract := consumerBuy.contract
private def purchase : Sale :=
  ⟨contract.id,contract.business,contract.customer,tool.id,⟨"Abschluss W82",time 3,.yes⟩,time 30,.yes,.no⟩

private def event (name : String) (when : Tick) : Event :=
  ⟨purchase.id,purchase.thing,⟨name,when,.yes⟩⟩
private def handover : Handover := ⟨event "Uhrzeitlich belegte Übergabe" (time 15 2730),.yes⟩
private def default : BuyerDefault := ⟨event "Belegter Annahmeverzug" (time 8 9720),.assessed .yes,purchase.buyer⟩
private def shipping : Dispatch :=
  ⟨event "Übergabe an den Spediteur" (time 10 1300),.yes,"Werkstatt F","Mara Lager","Spedition L",
   .freightCarrier,.yes,.yes,.no⟩
private def shippingBySeller : Dispatch := {shipping with appointedByBuyer := .no,previouslyNamedBySeller := .yes}
private def risk : RiskCase :=
  ⟨purchase,.businessToBusiness,⟨some handover,.yes⟩,⟨some default,.yes⟩,⟨some shipping,.yes⟩⟩
private def consumerRisk : RiskCase :=
  {risk with setting := .consumerGoodsSale,buyerDefault := ⟨none,.yes⟩}
private def archivedQuirk : RiskCase :=
  {risk with setting := .businessToBusiness,buyerDefault := ⟨none,.yes⟩,dispatch := ⟨some shippingBySeller,.yes⟩}

private def subst (consumer : Evidence := .no) : StatutoryScope :=
  ⟨purchase,some ⟨purchase.conclusion,date 3,.yes⟩,consumer,.yes⟩
private def defect (consumer : Evidence := .no) : DefectCase :=
  ⟨subst consumer,"Mikroriss im Schaft",.material,time 15 2730,
    .external ⟨purchase.id,purchase.thing,"Mikroriss im Schaft",time 15 2730,.material,.yes⟩⟩
private def knowledge (consumer : Evidence := .no) : BuyerKnowledge :=
  ⟨defect consumer,Matter.from (defect consumer),purchase.buyer,purchase.conclusion.atTime,.yes,.no,{}⟩
private def origin : MaterialOrigin := ⟨Matter.from (defect .no),"Edelstahlblock A",.entire,.yes,.yes⟩

private def product := "Interaktiver Inhalt S82"
private def digitalAgreement :=
  {consumerBuy with subject := product,promise := .produceContent product}
private def serviceAgreement :=
  {digitalAgreement with promise := .produceResultThroughService product}
private def datum : Thing :=
  ⟨{classification with subject := "CD H82"},.exclusiveContentCarrier product .yes⟩
private def independentFunction : Thing :=
  {datum with digital := .exclusiveContentCarrier product .no}
private def compound : Thing :=
  ⟨{classification with subject := "Anzeigegerät U82"},.containsOrConnects product .yes⟩
private def makeCarrier :=
  {consumerBuy with subject := datum.id,promise := .produceThing datum}
private def deliverCarrier :=
  {makeCarrier with promise := .deliverProduced datum}
private def makeCompound :=
  {consumerBuy with subject := compound.id,promise := .produceThing compound}
private def deliverCompound :=
  {makeCompound with promise := .deliverProduced compound}

private def duty : Duty := ⟨⟨consumerContract.id,product,"Einzelleistung L4",some "Serie R83"⟩,.yes,.unknown⟩
private def access : Delivery :=
  ⟨⟨"Berechtigung am Kundenportal gebucht",time 19 770,.yes⟩,duty.ref,.yes,
    .facility "Persönliches Postfach für Lieferung P" .yes,.accessTool .yes ⟨.yes,.no⟩,.complete⟩
private def file : ProvisionFile :=
  ⟨{contract := consumerContract,asOf := buy.asOf,
      product := ⟨product,.content ⟨.yes,.yes⟩,.yes,.no,.noPhysicalCarrier⟩,
      transition := .contractFrom2022},duty,access,.yes⟩
private def carrierFile : ProvisionFile := {file with context.product.carrier := .carriesOnlyThisContent}
private def streaming : ProvisionFile :=
  {file with
    context.product.kind := .service {enablesSharing := .yes,userUploadedOrCreatedDigitalData := .yes}
    delivery.provided := .accessibleService .yes}

private def openGuard (g : Guard) : Bool := !g.established && !g.established false

set_option maxHeartbeats 40000000
set_option maxRecDepth 16000

theorem production_delivery_and_market_fungibility_remain_separate :
    buy.sales.established ∧ buy.nonFungibleSale.established ∧
    ({buy with promise := .produceThing tool}.sales).established false ∧
    ({buy with promise := .deliverProduced {tool with classification.usuallyDefinedByCountMeasureOrWeight := .yes}}.nonFungibleSale).established false ∧
    openGuard ({buy with promise := .deliverProduced {tool with classification.usuallyDefinedByCountMeasureOrWeight := .unknown}}.nonFungibleSale) := by decide

theorem earliest_event_can_be_an_independent_acceptance_default :
    buy.riskTime risk = .known (time 8 9720) ∧
    buy.riskTime {risk with buyerDefault := ⟨none,.yes⟩} = .known (time 10 1300) ∧
    buy.riskTime {risk with buyerDefault := ⟨some {default with holderOfLegalAcceptanceDuty := "Fremder"},.yes⟩} = .known (time 10 1300) ∧
    buy.riskTime {risk with buyerDefault := ⟨some {default with basis := .assessed .unknown},.yes⟩} = .unknown ∧
    buy.riskTime {risk with buyerDefault := ⟨some {default with basis := .assessed .disputed},.yes⟩} = .disputed :=
  by decide

theorem cargo_kind_destination_chronology_and_same_contract_are_required :
    buy.riskTime {archivedQuirk with dispatch := ⟨some {shipping with destination := shipping.placeOfPerformance},.yes⟩} = .known (time 15 2730) ∧
    buy.riskTime {archivedQuirk with dispatch := ⟨some {shipping with event := event "Vor Vertragsschluss" (time 2)},.yes⟩} = .known (time 15 2730) ∧
    buy.riskTime {archivedQuirk with dispatch := ⟨some {shipping with event.thing := "Anderer Gegenstand"},.yes⟩} = .known (time 15 2730) ∧
    buy.riskTime {archivedQuirk with sale.buyer := "Fremder Käufer"} = .disputed ∧
    buy.nonFungibleSale.established :=
  by decide

theorem consumer_dispatch_is_qualified_only_if_appointed_and_not_previously_named :
    consumerBuy.riskTime consumerRisk = .known (time 10 1300) ∧
    consumerBuy.riskTime {consumerRisk with dispatch := ⟨some {shipping with appointedByBuyer := .no},.yes⟩} = .known (time 15 2730) ∧
    consumerBuy.riskTime {consumerRisk with dispatch := ⟨some {shipping with previouslyNamedBySeller := .yes},.yes⟩} = .known (time 15 2730) ∧
    consumerBuy.riskTime {consumerRisk with dispatch := ⟨some {shipping with previouslyNamedBySeller := .unknown},.yes⟩} = .unknown :=
  by decide

theorem defect_knowledge_uses_actual_knowledge_and_consumer_purchase_exception :
    (buy.materialKnowledgeBar origin (knowledge .no) .entire).established ∧
    (buy.materialKnowledgeBar origin {knowledge .no with examinedAt := time 4} .entire).established false ∧
    (buy.materialKnowledgeBar origin {knowledge .no with actuallyKnew := .no,remainedUnawareThroughGrossNegligence := .yes} .entire).established false ∧
    (consumerBuy.materialKnowledgeBar origin (knowledge .yes) .entire).established false ∧
    (buy.materialKnowledgeBar origin (knowledge .unknown) .entire).established ∧
    openGuard ({buy with contract.customerStatus := .given .unknown}.materialKnowledgeBar origin (knowledge .unknown) .entire) :=
  by decide

theorem carrier_production_and_carrier_delivery_preserve_the_correct_regimes :
    (makeCarrier.workExclusion (.physical datum.id)).established ∧
    (makeCarrier.sales).established false ∧
    (deliverCarrier.workExclusion .entire).established false ∧
    (deliverCarrier.salesExclusion (.physical datum.id)).established ∧
    deliverCarrier.sales.established ∧
    ({deliverCarrier with promise := .deliverProduced independentFunction}.salesExclusion .entire).established false :=
  by decide

theorem provision_is_unit_specific_and_direct_or_via_designated_facility :
    digitalAgreement.provisionTime .producedContent .entire file = some (time 19 770) ∧
    digitalAgreement.provisionTime .producedContent .entire
      {file with delivery.recipient := .facility "Nicht bestimmtes Postfach" .no} = none ∧
    digitalAgreement.provisionTime .producedContent .entire
      {file with delivery.event.atTime := time 2} = none ∧
    digitalAgreement.provisionTime .producedContent .entire
      {file with delivery.ref.series := some "Andere Serie"} = none ∧
    digitalAgreement.provisionTime .producedContent .entire
      {file with delivery.provided := .accessTool .no ⟨.yes,.yes⟩} = none :=
  by decide

theorem actual_digital_provision_of_exclusive_carrier_differs_from_mere_handover :
    makeCarrier.provisionTime .producedCarrier .entire carrierFile = some (time 19 770) ∧
    makeCarrier.provisionTime .producedCarrier .entire {carrierFile with delivery.provided := .other} = none ∧
    deliverCarrier.provisionTime .deliveredCarrier .entire carrierFile = none ∧
    serviceAgreement.provisionTime .resultThroughService .entire streaming = some (time 19 770) ∧
    serviceAgreement.provisionTime .resultThroughService .entire file = none ∧
    digitalAgreement.provisionTime .producedContent .entire streaming = none :=
  by decide

theorem correlated_scope_keeps_both_connected_routes_out_of_the_physical_component :
    (makeCompound.workExclusion (.digital product)).established ∧
    (makeCompound.workExclusion .entire).established false ∧
    (makeCompound.workExclusion (.physical compound.id)).established false ∧
    (deliverCompound.salesExclusion (.digital product)).established ∧
    (deliverCompound.salesExclusion (.digital "Anderes Produkt")).established false ∧
    (deliverCompound.salesExclusion .entire).established false ∧
    (deliverCompound.salesExclusion (.physical compound.id)).established false ∧
    makeCompound.provisionTime .connectedManufacture (.digital product) file = none ∧
    makeCompound.provisionTime .connectedManufacture (.digital product) file (.corresponding .yes) = some (time 19 770) ∧
    makeCompound.provisionTime .connectedManufacture (.physical compound.id) file (.corresponding .yes) = none :=
  by decide

theorem inconsistent_risk_classification_does_not_advance_risk :
    consumerBuy.checkout.roles.established ∧
    consumerBuy.riskTime archivedQuirk = .disputed ∧
    consumerBuy.riskTime {archivedQuirk with setting := .consumerGoodsSale} = .known (time 15 2730) :=
  by decide

theorem known_defect_bar_is_refuted_for_nonexistent_contract_portions :
    (buy.materialKnowledgeBar {origin with portion := .physical "Unbeteiligte Sache"}
      (knowledge .no) (.physical "Unbeteiligte Sache")).established false ∧
    (buy.materialKnowledgeBar {origin with portion := .digital "Nicht geschuldetes Digitalprodukt"}
      (knowledge .no) (.digital "Nicht geschuldetes Digitalprodukt")).established false :=
  by decide

theorem inconsistent_consumer_goods_records_leave_the_knowledge_bar_open :
    consumerBuy.checkout.roles.established ∧
    openGuard (consumerBuy.materialKnowledgeBar origin (knowledge .no) .entire) ∧
    (consumerBuy.materialKnowledgeBar origin (knowledge .yes) .entire).established false :=
  by decide

#print axioms production_delivery_and_market_fungibility_remain_separate
#print axioms earliest_event_can_be_an_independent_acceptance_default
#print axioms cargo_kind_destination_chronology_and_same_contract_are_required
#print axioms consumer_dispatch_is_qualified_only_if_appointed_and_not_previously_named
#print axioms defect_knowledge_uses_actual_knowledge_and_consumer_purchase_exception
#print axioms carrier_production_and_carrier_delivery_preserve_the_correct_regimes
#print axioms provision_is_unit_specific_and_direct_or_via_designated_facility
#print axioms actual_digital_provision_of_exclusive_carrier_differs_from_mere_handover
#print axioms correlated_scope_keeps_both_connected_routes_out_of_the_physical_component
#print axioms inconsistent_risk_classification_does_not_advance_risk
#print axioms known_defect_bar_is_refuted_for_nonexistent_contract_portions
#print axioms inconsistent_consumer_goods_records_leave_the_knowledge_bar_open
end GermanLegalLean.Independent.ManufacturedDeliveries
