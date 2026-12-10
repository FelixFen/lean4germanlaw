import GermanLegalLean.Statutes.BGB.ManufacturedDeliveries

namespace GermanLegalLean.BGB.ManufacturedDeliveryCases

open Std.Time
open PurchaseObligationsAndLegalDefects (Sale)
open PurchasePriceReductionAndWarranties (BuyerKnowledge)
open PurchaseDefectRemediesAndLimitation (DefectCase StatutoryScope)
open PurchaseCureAndDeadlines (Matter)
open PurchaseRiskAndCosts (Event RiskCase Dispatch)
open ConsumerContractScope (Contract)
open DigitalProductScope (Duty Delivery)
open ManufacturedDeliveries
open WorkContracts.Examples (day)

private def whenDay (d : Day.Ordinal) : Tick := (day 2031 4 d).tick?.getD 0
private def saleContract : Contract :=
  ⟨"L-380","Fährbetrieb Blau","Werkstatt Aumühle",whenDay 2,.yes,.yes,.given .no,.given .yes,.yes⟩
private def controlBlock : Objects.Classification := {
  subject := "Steuerblock C6"
  kind := .corporeal
  excludedByAnotherClassificationRule := .no
  movable := .yes
  usuallyDefinedByCountMeasureOrWeight := .no
}
private def assembly : Thing := ⟨controlBlock,.none⟩
private def saleAgreement : Agreement :=
  ⟨saleContract,whenDay 28,assembly.id,.deliverProduced assembly,.yes,.no,.nonAuction⟩
private def consumerSale : Agreement :=
  {saleAgreement with contract.customerStatus := .given .yes}
private def serialAssembly : Thing :=
  {assembly with classification.usuallyDefinedByCountMeasureOrWeight := .yes}
private def tradeUncertain : Thing :=
  {assembly with classification.usuallyDefinedByCountMeasureOrWeight := .unknown}

private def bought : Sale :=
  ⟨saleContract.id,saleContract.business,saleContract.customer,assembly.id,
    ⟨"Annahme L-380",saleContract.atTime,.yes⟩,saleAgreement.asOf,.yes,.no⟩

private def transfer (id : String) (d : Day.Ordinal) : Event :=
  ⟨bought.id,bought.thing,⟨id,whenDay d,.yes⟩⟩
private def dispatch : Dispatch :=
  ⟨transfer "Übernahme durch Spedition W17" 12,.yes,"Werkstatt Nord","Hafen 2","Spedition W17",
    .forwardingAgent,.yes,.no,.yes⟩
private def risk : RiskCase :=
  ⟨bought,.businessToBusiness,⟨some ⟨transfer "Aushändigung C6" 18,.yes⟩,.yes⟩,
   ⟨none,.yes⟩,⟨some dispatch,.yes⟩⟩
private def arrivalDefault : PurchaseRiskAndCosts.BuyerDefault :=
  ⟨transfer "Annahmeverzug C6" 10,.assessed .yes,bought.buyer⟩

private def statutory : StatutoryScope :=
  ⟨bought,some ⟨bought.conclusion,day 2031 4 2,.yes⟩,.no,.yes⟩
private def materialDefect : DefectCase :=
  ⟨statutory,"Riss an Ansatz Q14",.material,whenDay 18,
    .external ⟨bought.id,bought.thing,"Riss an Ansatz Q14",whenDay 18,.material,.yes⟩⟩
private def known : BuyerKnowledge :=
  ⟨materialDefect,Matter.from materialDefect,bought.buyer,bought.conclusion.atTime,.yes,.no,{}⟩
private def sourceMaterial : MaterialOrigin := ⟨Matter.from materialDefect,"Gussrohling G67",.entire,.yes,.yes⟩

private def contentProduct := "interaktiver Lehrgang N1"
private def digitalContract : Contract :=
  ⟨"D-74","Sina Hein","Studio Klang",whenDay 3,.yes,.yes,.given .yes,.given .yes,.yes⟩
private def digitalAgreement : Agreement :=
  ⟨digitalContract,whenDay 28,contentProduct,.produceContent contentProduct,.yes,.no,.nonAuction⟩
private def carrier : Thing :=
  {classification := {assembly.classification with subject := "Datenträger N1"},
   digital := .exclusiveContentCarrier contentProduct .yes}
private def combination : Thing :=
  {classification := {assembly.classification with subject := "Audioautomat W2"},
   digital := .containsOrConnects contentProduct .yes}
private def producedCarrier : Agreement :=
  {digitalAgreement with subject := carrier.id,promise := .produceThing carrier}
private def deliveredCarrier : Agreement := {producedCarrier with promise := .deliverProduced carrier}
private def combinedWork : Agreement := {digitalAgreement with subject := combination.id,promise := .produceThing combination}
private def combinedSale : Agreement := {combinedWork with promise := .deliverProduced combination}
private def serviceAgreement : Agreement := {digitalAgreement with promise := .produceResultThroughService contentProduct}

private def unitDuty : Duty := ⟨⟨digitalContract.id,contentProduct,"Einheit 2",some "vereinbarte Bereitstellungsreihe"⟩,.yes,.unknown⟩
private def event : Delivery :=
  ⟨⟨"Benannter Download für Einheit 2",whenDay 14,.yes⟩,unitDuty.ref,.yes,.directlyTo digitalContract.customer,
    .downloadTool .yes ⟨.no,.yes⟩,.complete⟩
private def provision : ProvisionFile := ⟨
  {contract := digitalContract,asOf := digitalAgreement.asOf,
    product := ⟨contentProduct,.content ⟨.yes,.yes⟩,.yes,.yes,.noPhysicalCarrier⟩},
  unitDuty,event,.yes⟩
private def serviceProvision : ProvisionFile :=
  {provision with
    context.product.kind := .service {enablesCreation := .yes}
    delivery.provided := .accessibleService .yes}

private def unsettled (g : Guard) : Bool := !g.established && !g.established false

set_option maxRecDepth 8192
set_option maxHeartbeats 18000000

theorem sales_and_supplementary_work_rules_have_different_object_requirements :
    saleAgreement.sales.established ∧ saleAgreement.nonFungibleSale.established ∧
    ({saleAgreement with promise := .deliverProduced serialAssembly}).sales.established ∧
    ({saleAgreement with promise := .deliverProduced serialAssembly}).nonFungibleSale.established false ∧
    unsettled ({saleAgreement with promise := .deliverProduced tradeUncertain}).nonFungibleSale ∧
    ({saleAgreement with promise := .produceThing assembly}).sales.established false ∧
    ({saleAgreement with promise := .deliverProduced {assembly with classification.movable := .no}}).sales.established false :=
  by decide

theorem known_defect_from_customer_material_uses_actual_knowledge_and_the_correct_defect :
    (saleAgreement.materialKnowledgeBar sourceMaterial known .entire).established ∧
    (saleAgreement.materialKnowledgeBar {sourceMaterial with matter.defect := "anderer Riss"} known .entire).established false ∧
    (saleAgreement.materialKnowledgeBar {sourceMaterial with causedThisDefect := .no} known .entire).established false ∧
    (saleAgreement.materialKnowledgeBar sourceMaterial {known with examinedAt := whenDay 3} .entire).established false ∧
    (saleAgreement.materialKnowledgeBar sourceMaterial {known with actuallyKnew := .no} .entire).established false ∧
    (consumerSale.materialKnowledgeBar sourceMaterial {known with defect.statutory.consumerGoodsRulesApply := .yes} .entire).established false ∧
    unsettled (consumerSale.materialKnowledgeBar sourceMaterial known .entire) ∧
    (saleAgreement.materialKnowledgeBar {sourceMaterial with portion := .digital "fremde App"}
      known (.digital "fremde App")).established false ∧
    (saleAgreement.materialKnowledgeBar {sourceMaterial with portion := .physical "fremde Sache"}
      known (.physical "fremde Sache")).established false ∧
    unsettled (saleAgreement.materialKnowledgeBar {sourceMaterial with causedThisDefect := .unknown} known .entire) :=
  by decide

theorem supplementary_timing_uses_the_earliest_qualified_purchase_event :
    saleAgreement.riskTime risk = .known (whenDay 12) ∧
    saleAgreement.riskTime {risk with dispatch := ⟨none,.yes⟩} = .known (whenDay 18) ∧
    consumerSale.riskTime {risk with setting := .consumerGoodsSale} = .known (whenDay 18) ∧
    consumerSale.riskTime risk = .disputed ∧
    saleAgreement.riskTime {risk with buyerDefault := ⟨some arrivalDefault,.yes⟩} = .known (whenDay 10) ∧
    saleAgreement.riskTime {risk with dispatch := ⟨none,.unknown⟩} = .unknown ∧
    saleAgreement.riskTime {risk with sale.thing := "andere Sache"} = .disputed ∧
    (saleAgreement.beforeRiskTrigger risk ⟨"Verlust am 11. April",whenDay 11,.yes⟩).established ∧
    (saleAgreement.beforeRiskTrigger risk ⟨"Verlust am 13. April",whenDay 13,.yes⟩).established false ∧
    unsettled (saleAgreement.beforeRiskTrigger risk ⟨"Verlust bei gleicher Zeitmarke",whenDay 12,.yes⟩) :=
  by decide

theorem work_and_sales_referrals_distinguish_exclusive_carriers_from_the_digital_portion :
    (digitalAgreement.digitalRegime .producedContent .entire).established ∧
    (serviceAgreement.digitalRegime .resultThroughService .entire).established ∧
    (producedCarrier.workExclusion .entire).established ∧
    (producedCarrier.salesExclusion .entire).established false ∧
    (deliveredCarrier.salesExclusion .entire).established ∧
    (deliveredCarrier.salesExclusion (.physical carrier.id)).established ∧
    (deliveredCarrier.workExclusion .entire).established false ∧
    combinedSale.sales.established ∧
    (combinedSale.salesExclusion (.digital contentProduct)).established ∧
    (combinedSale.salesExclusion (.physical combination.id)).established false ∧
    (combinedWork.workExclusion (.digital contentProduct)).established ∧
    (combinedWork.workExclusion (.digital "anderes Digitalprodukt")).established false ∧
    (combinedWork.workExclusion (.physical combination.id)).established false ∧
    ({digitalAgreement with contract.customerStatus := .given .no}.workExclusion .entire).established false :=
  by decide

theorem digital_provision_requires_the_designated_unit_recipient_and_kind :
    digitalAgreement.provisionTime .producedContent .entire provision = some (whenDay 14) ∧
    serviceAgreement.provisionTime .resultThroughService .entire serviceProvision = some (whenDay 14) ∧
    producedCarrier.provisionTime .producedCarrier .entire provision = some (whenDay 14) ∧
    (serviceAgreement.provisionSubstitutes .resultThroughService .entire provision).established false ∧
    (digitalAgreement.provisionSubstitutes .producedContent .entire
      {provision with delivery.recipient := .directlyTo "anderer Verbraucher"}).established false ∧
    (digitalAgreement.provisionSubstitutes .producedContent .entire
      {provision with delivery.ref.item := "Einheit 1"}).established false ∧
    (digitalAgreement.provisionSubstitutes .producedContent .entire
      {provision with delivery.quantity := .onlyPart .no}).established false :=
  by decide

theorem mixed_work_exclusion_holds_with_open_provision_interpretation :
    let portion := Portion.digital contentProduct
    (combinedWork.workExclusion portion).established ∧
    unsettled (combinedWork.provisionSubstitutes .connectedManufacture portion provision) ∧
    (combinedWork.provisionSubstitutes .connectedManufacture portion provision .directOnly).established false ∧
    combinedWork.provisionTime .connectedManufacture portion provision (.corresponding .yes) = some (whenDay 14) :=
  by decide

private def stem := "manufactured-delivery-"

private def finding (a : Agreement) (id source text : String) (guard : Guard)
    (atTime : Option Tick := none) (portion : Portion := .entire) : Branch String :=
  ⟨stem ++ id,[source],a.contract.id ++ " · " ++ a.subject ++ " · " ++ portion.label,text,guard,atTime⟩

private def demo (a : Agreement) (id description : String) (findings : List (Branch String)) : PackageCase :=
  ⟨stem ++ id,description,findings,some a.asOf,[],[]⟩

private def saleCase (a : Agreement) (id description : String) (r : RiskCase)
    (e : PerformanceBreach.Occurrence := ⟨"Schadensfall zur Verweisungsprüfung",whenDay 15,.yes⟩) : PackageCase :=
  let t := match a.riskTime r with | .known n => some n | _ => none
  let sections := String.intercalate ", " ([Supplement.creditorCooperation,.followupPeriod,.allocableFailure,.freeEnding,.estimate].map Supplement.section)
  demo a id description [
    finding a "purchase" salesSource "Der Vertrag über die Lieferung der bezeichneten herzustellenden beweglichen Sache unterliegt dem Kaufrecht." a.sales,
    finding a "supplemental" supplementSource s!"Ergänzend sind die §§ {sections} auf den Vertrag anwendbar." a.nonFungibleSale,
    finding a "risk-time" supplementSource "Der maßgebliche Zeitpunkt nach §§ 446 und 447 ersetzt den Bezug zur Abnahme."
      (a.riskTrigger r) t,
    finding a "damage-before-risk" supplementSource "Das geprüfte Verlustereignis liegt vor dem maßgeblichen Zeitpunkt nach §§ 446 und 447."
      (a.beforeRiskTrigger r e) (some e.atTime)]

private def knowledgeCase (id description : String) (m : MaterialOrigin) (k : BuyerKnowledge)
    (a : Agreement := saleAgreement) : PackageCase :=
  demo a id description [
    finding a "knowledge" knowledgeSource
      "Die Rechte wegen des bezeichneten bekannten Mangels sind nach § 442 Abs. 1 Satz 1 ausgeschlossen."
      (a.materialKnowledgeBar m k m.portion) (some a.contract.atTime) m.portion]

private def scopeCase (a : Agreement) (id description : String) (route : DigitalRoute)
    (portion : Portion) (p : ProvisionFile) (reading : MixedProvisionReading := .unknown) : PackageCase :=
  let digital := a.digitalRegime route portion
  let work := a.workExclusion portion
  let sales := a.salesExclusion portion
  let t := a.provisionTime route portion p reading
  demo a id description ([
    finding a "route" route.source "Die bezeichnete Vertragsart und der bezeichnete Leistungsanteil fallen unter die Sonderregel."
      digital none portion,
    finding a "work-defects" workExclusionSource "Die §§ 633–639 über die Mängelrechte und § 640 über die Abnahme werden im geprüften Rahmen verdrängt."
      work none portion,
    finding a "digital-replacing-work" workReplacementSource "Die Vorschriften über digitale Produkte treten an die Stelle der verdrängten Werkvertragsregeln."
      work none portion,
    finding a "sale-defects" carrierDeliverySource
      "§ 433 Abs. 1 Satz 2, §§ 434–442, § 475 Abs. 3 Satz 1 und Abs. 5–7 sowie §§ 476–477 über Mängelrechte werden im geprüften Rahmen verdrängt."
      sales none portion,
    finding a "digital-replacing-sale" salesReplacementSource "Die Vorschriften über digitale Produkte treten an die Stelle der verdrängten Kaufregeln."
      sales none portion] ++
    if route.forDelivery then [] else [
      finding a "provision-trigger" provisionSource
        "Die nachgewiesene Bereitstellung der bezeichneten Einheit ersetzt für §§ 641, 644 und 645 den Zeitpunkt der Abnahme."
        (a.provisionSubstitutes route portion p reading) t portion])

def package : Package :=
  ⟨"manufactured-deliveries","Werklieferung und Herstellung digitaler Produkte nach § 650 BGB",[
    saleCase saleAgreement "unique-produced-item" "Das Werk ist beweglich und individuell. Vor der Aushändigung am 18. April ist die Sache mit qualifiziertem Versand am 12. April übergeben." risk,
    saleCase {saleAgreement with promise := .deliverProduced serialAssembly}
      "fungible-series" "Die gelieferte Sache wird im Verkehr regelmäßig nach Zahl, Maß oder Gewicht bestimmt." risk,
    saleCase {saleAgreement with promise := .deliverProduced tradeUncertain}
      "market-custom-open" "Die Verkehrspraxis zur näheren Bestimmung der Sache ist ungeklärt." risk,
    saleCase {saleAgreement with promise := .produceThing assembly}
      "production-without-delivery" "Der Vertragsgegenstand ist die Herstellung. Die Lieferung als Vertragsgegenstand fehlt." risk,
    saleCase saleAgreement "physical-handover" "Die Kaufakte schließt einen früheren Gefahrübergang aus. Die Aushändigung erfolgte am 18. April."
      {risk with dispatch := ⟨none,.yes⟩},
    saleCase saleAgreement "shipping-evidence-open" "Die Aushändigung ist belegt. Ob ein früherer Gefahrübergang beim Versand eintrat, bleibt offen."
      {risk with dispatch := ⟨none,.unknown⟩},
    saleCase consumerSale "consumer-risk" "Im Verbrauchsgüterkauf scheidet die vom Unternehmer benannte Spedition als vorgezogener Weg zum Gefahrübergang aus."
      {risk with setting := .consumerGoodsSale},
    saleCase consumerSale "contradictory-risk-regime" "Die Kaufakte ordnet dasselbe Geschäft trotz belegter Verbrauchereigenschaft als Geschäft zwischen Unternehmern ein."
      risk,
    knowledgeCase "known-material-defect" "Der Käufer kannte den konkreten Riss beim Vertragsschluss. Der von ihm gelieferte Gussrohling war die Ursache." sourceMaterial known,
    knowledgeCase "unknown-causation" "Der festgestellte Mangel war bekannt. Ob ihn gerade der gelieferte Stoff verursachte, ist offen."
      {sourceMaterial with causedThisDefect := .unknown} known,
    knowledgeCase "wrong-time-for-knowledge" "Die konkrete Kenntnis ist erst für den Folgetag belegt."
      sourceMaterial {known with examinedAt := whenDay 3},
    knowledgeCase "consumer-knowledge-exclusion" "Bei belegtem Verbrauchsgüterkauf ist § 442 durch § 475 Abs. 3 Satz 2 ausgeschlossen."
      sourceMaterial {known with defect.statutory.consumerGoodsRulesApply := .yes} consumerSale,
    knowledgeCase "conflicting-consumer-knowledge" "Die kaufrechtliche Mangelakte weist den ergänzenden Verbraucherschutz als unanwendbar aus. Die geprüften Rollen und Umstände stützen das Gegenteil."
      sourceMaterial known consumerSale,
    knowledgeCase "unrelated-part" "Der Stoffbefund wird für einen fremden, im Vertrag nicht bezeichneten Sachteil vorgelegt."
      {sourceMaterial with portion := .physical "fremde Sache"} known,
    scopeCase digitalAgreement "content-download" "Der geeignete Download für die geschuldete zweite Einheit ist dem Verbraucher am 14. April zugänglich."
      .producedContent .entire provision,
    scopeCase serviceAgreement "accessible-service" "Die konkret geschuldete digitale Dienstleistung kann am 14. April vom Verbraucher benutzt werden."
      .resultThroughService .entire serviceProvision,
    scopeCase producedCarrier "carrier-produced" "Geschuldet ist die Herstellung eines ausschließlich als Träger des bezeichneten digitalen Inhalts dienenden Datenträgers."
      .producedCarrier .entire provision,
    scopeCase deliveredCarrier "carrier-delivered" "Geschuldet ist die Lieferung eines herzustellenden, ausschließlich für den digitalen Inhalt genutzten Datenträgers."
      .deliveredCarrier .entire provision,
    scopeCase deliveredCarrier "carrier-body" "Der behauptete Mangel betrifft den Körper des ausschließlich als Datenträger dienenden Gegenstands."
      .deliveredCarrier (.physical carrier.id) provision,
    scopeCase {deliveredCarrier with promise := .deliverProduced {carrier with digital := .exclusiveContentCarrier contentProduct .no}}
      "carrier-not-exclusive" "Der Datenträger hat nachweislich weitere Funktionen." .deliveredCarrier .entire provision,
    scopeCase digitalAgreement "different-instance" "Der Zugriff betrifft die erste Einheit. Geprüft wird ausschließlich die zweite Einheit."
      .producedContent .entire {provision with delivery.ref.item := "Einheit 1"},
    scopeCase digitalAgreement "wrong-recipient" "Der Zugriff wurde einer anderen Person eröffnet."
      .producedContent .entire {provision with delivery.recipient := .directlyTo "andere Person"},
    scopeCase {digitalAgreement with contract.customerStatus := .given .no}
      "outside-consumer-contract" "Der Besteller handelt bei diesem Vertrag nachweislich nicht als Verbraucher."
      .producedContent .entire provision,
    scopeCase combinedWork "digital-component-of-work" "Die Produktion des Audioautomaten enthält den konkret bezeichneten digitalen Bestandteil. Die Reichweite der zeitlichen Maßgabe ist ungeklärt."
      .connectedManufacture (.digital contentProduct) provision,
    scopeCase combinedWork "physical-component-of-work" "Geprüft wird ausschließlich der körperliche Teil desselben Herstellungsvertrags."
      .connectedManufacture (.physical combination.id) provision,
    scopeCase combinedSale "digital-component-of-delivery" "Die Herstellung und Lieferung des Audioautomaten erfasst den konkret bezeichneten digitalen Bestandteil."
      .connectedDelivery (.digital contentProduct) provision,
    scopeCase combinedSale "physical-component-of-delivery" "Geprüft wird ausschließlich der körperliche Teil desselben Liefervertrags."
      .connectedDelivery (.physical combination.id) provision,
    scopeCase combinedWork "mixed-corresponding-profile" "Das gesetzte Auslegungsprofil erstreckt die Bereitstellungsmaßgabe auf den konkreten digitalen Bestandteil."
      .connectedManufacture (.digital contentProduct) provision (.corresponding .yes),
    scopeCase combinedWork "mixed-direct-profile" "Das gesetzte Auslegungsprofil beschränkt die Bereitstellungsmaßgabe auf unmittelbare Herstellungsfälle."
      .connectedManufacture (.digital contentProduct) provision .directOnly
  ]⟩

end GermanLegalLean.BGB.ManufacturedDeliveryCases
