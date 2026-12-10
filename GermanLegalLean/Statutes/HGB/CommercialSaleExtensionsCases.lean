import GermanLegalLean.Statutes.HGB.CommercialSaleExtensions

namespace GermanLegalLean.HGB.CommercialSaleExtensions
namespace Examples

def goods : Review := ⟨CommercialSale.baseline,.no,.unresolved,.no,.yes,.no⟩
def securities : Review :=
  {goods with
    trade := {goods.trade with subject := .securities}
    securitiesPurchase := .yes
    securityForm := .certificated}
def electronics : Review := {securities with securityForm := .electronic .yes}
def invalidElectronic : Review := {securities with securityForm := .electronic .no}
def electronicOpen : Review := {securities with securityForm := .electronic .unknown}
def pledge : Review := {securities with securitiesPurchase := .no}
def ordinaryReceivable : Review := {securities with trade := {securities.trade with subject := .other}}
def securitiesOneSided : Review :=
  {securities with trade := {securities.trade with sellerBusiness := ⟨.no,.no,.no⟩}}

def manufactured : Review :=
  {goods with
    trade := {goods.trade with subject := .movablesToBeMade}
    deliveryOfGoodsIsContractualObject := .yes
    manufactureOrProductionOwed := .yes}
def assetToInstall : Review := {manufactured with trade := {manufactured.trade with id := "Bauteillieferung Silo A"}}
def mainlyInstallation : Review := {manufactured with deliveryOfGoodsIsContractualObject := .no}
def manufactureDisputed : Review := {manufactured with manufactureOrProductionOwed := .disputed}
def noMovableDelivery : Review := {manufactured with movableWhenDelivered := .no}
def movementUnknown : Review := {manufactured with movableWhenDelivered := .unknown}
def onlyFinishedGoods : Review := {manufactured with manufactureOrProductionOwed := .no}
def oneSided : Review := {manufactured with trade := {manufactured.trade with buyerBusiness := ⟨.no,.no,.no⟩}}
def privateContract : Review :=
  {oneSided with trade := {oneSided.trade with sellerBusiness := ⟨.no,.no,.no⟩}}
def knownNoncommercialEmployment : Review :=
  {manufactured with trade := {manufactured.trade with buyerBusiness := ⟨.yes,.no,.yes⟩}}
def buyerStatusOpen : Review := {manufactured with trade := {manufactured.trade with buyerBusiness := ⟨.unknown,.yes,.no⟩}}
def overruledVersion : Review :=
  {manufactured with trade := {manufactured.trade with assessment := {manufactured.trade.assessment with pinnedVersionApplies := .no}}}
def unknownSubject : Review := {manufactured with trade := {manufactured.trade with subject := .unresolved}}

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem securities_extension_covers_qualified_purchases_and_electronic_issue :
    securities.securitiesExtension.established ∧ electronics.securitiesExtension.established ∧
    invalidElectronic.securitiesExtension.established false ∧ pledge.securitiesExtension.established false ∧
    ordinaryReceivable.securitiesExtension.established false ∧
    !(electronicOpen.securitiesExtension.established || electronicOpen.securitiesExtension.established false) := by decide

theorem manufactured_or_produced_goods_must_be_movable_when_delivered :
    manufactured.manufactureExtension.established ∧ assetToInstall.manufactureExtension.established ∧
    onlyFinishedGoods.manufactureExtension.established false ∧
    mainlyInstallation.manufactureExtension.established false ∧ noMovableDelivery.manufactureExtension.established false ∧
    !(movementUnknown.manufactureExtension.established || movementUnknown.manufactureExtension.established false) ∧
    !(manufactureDisputed.manufactureExtension.established || manufactureDisputed.manufactureExtension.established false) := by decide

theorem extended_subject_matter_does_not_remove_specific_bilateral_requirements :
    (securitiesOneSided.coveredFor .section373).established ∧ (securitiesOneSided.coveredFor .section377).established false ∧
    (oneSided.coveredFor .section376).established ∧ (oneSided.coveredFor .section379).established false ∧
    (knownNoncommercialEmployment.coveredFor .section377).established false ∧
    !((buyerStatusOpen.coveredFor .section377).established || (buyerStatusOpen.coveredFor .section377).established false) := by decide

theorem direct_goods_scope_and_contract_applicability_remain_distinct :
    (goods.coveredFor .section377).established ∧ goods.securitiesExtension.established false ∧
    goods.manufactureExtension.established false ∧ privateContract.manufactureExtension.established false ∧
    overruledVersion.manufactureExtension.established false ∧
    !((unknownSubject.coveredFor .section377).established || (unknownSubject.coveredFor .section377).established false) := by decide

private def row (id description : String) (r : Review) : BGB.PackageCase :=
  let check := r.trade.assessment
  ⟨"hgb-commercial-sale-extensions-" ++ id,description,[
    check.finding securitiesSource [securitiesSource] "Die Handelskaufvorschriften sind für den Wertpapierkauf eröffnet"
      r.securitiesExtension,
    check.finding manufactureSource [manufactureSource]
      "Die Handelskaufvorschriften sind für die Lieferung der herzustellenden oder zu erzeugenden beweglichen Sache eröffnet"
      r.manufactureExtension,
    check.finding (securitiesSource ++ ".section373") [securitiesSource,manufactureSource]
      "Gegenstand und Handelsgeschäft liegen im Anwendungsbereich von § 373 HGB" (r.coveredFor .section373),
    check.finding (manufactureSource ++ ".section377") [securitiesSource,manufactureSource]
      "Gegenstand und beiderseitiges Handelsgeschäft liegen im Anwendungsbereich von § 377 HGB" (r.coveredFor .section377),
    check.finding (manufactureSource ++ ".section379") [securitiesSource,manufactureSource]
      "Gegenstand und beiderseitiges Handelsgeschäft liegen im Anwendungsbereich von § 379 HGB" (r.coveredFor .section379)
  ],check.asOf.tick?,[],[]⟩

def cases : List BGB.PackageCase := [
  row "certificated-security" "Zwei Kaufleute schließen für ihre Handelsgewerbe einen Wertpapierkauf." securities,
  row "electronic-security" "Gekauft wird ein wirksam nach dem eWpG begebenes elektronisches Wertpapier." electronics,
  row "invalid-electronic-issue" "Der angebliche elektronische Wertpapierkauf betrifft ein nicht wirksam begebenes Papier."
    invalidElectronic,
  row "electronic-issue-open" "Die wirksame Begebung des elektronischen Wertpapiers ist offen." electronicOpen,
  row "security-pledge" "Die Parteien vereinbaren die Verpfändung eines Wertpapiers." pledge,
  row "ordinary-receivable" "Der Kauf betrifft eine gewöhnliche unverbriefte Forderung ohne Wertpapiereigenschaft."
    ordinaryReceivable,
  row "one-sided-security-purchase" "Der Wertpapierkauf ist nur für die Käuferin ein Handelsgeschäft." securitiesOneSided,
  row "manufactured-item" "Der Betrieb liefert eine für die Käuferin noch anzufertigende bewegliche Maschine." manufactured,
  row "parts-before-installation" "Die vertraglich zu liefernden, noch herzustellenden Teile sind bei Lieferung beweglich."
    assetToInstall,
  row "installation-primary" "Ein fest eingebautes Gesamtwerk ist der Schwerpunkt der geschuldeten Leistung."
    mainlyInstallation,
  row "manufacture-duty-disputed" "Die vertragliche Herstellungspflicht ist streitig." manufactureDisputed,
  row "immovable-at-delivery" "Bei Lieferung ist der einheitlich geschuldete Gegenstand unbeweglich." noMovableDelivery,
  row "movement-open" "Die Beweglichkeit bei Lieferung bleibt offen." movementUnknown,
  row "already-finished" "Die Herstellung der bereits fertigen Sache ist nicht geschuldet." onlyFinishedGoods,
  row "one-sided-manufacturing-deal" "Der Herstellungsauftrag ist nur für den Lieferanten ein Handelsgeschäft." oneSided,
  row "private-deal" "Das Geschäft gehört zu keinem Handelsgewerbe." privateContract,
  row "merchant-private-deal" "Die Käuferin ist Kaufmann, handelt aber erwiesenermaßen privat." knownNoncommercialEmployment,
  row "buyer-status-open" "Die Kaufmannseigenschaft der Käuferin bleibt offen." buyerStatusOpen,
  row "version-inapplicable" "Die geprüfte Normfassung ist für den Vertrag zeitlich nicht anwendbar." overruledVersion,
  row "subject-open" "Der Vertragsgegenstand ist rechtlich noch nicht eingeordnet." unknownSubject,
  row "direct-purchase" "Der Kauf beweglicher Lagerware fällt unmittelbar unter den Handelskauf." goods
]

end Examples

def package : BGB.Package := ⟨"commercial-sale-extensions","§ 381 HGB – Wertpapierkauf und Werklieferungsvertrag",Examples.cases⟩

end GermanLegalLean.HGB.CommercialSaleExtensions
