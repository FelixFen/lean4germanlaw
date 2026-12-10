import GermanLegalLean.Statutes.BGB.PurchaseRiskAndCosts
import GermanLegalLean.Statutes.BGB.PurchasePriceReductionAndWarranties
import GermanLegalLean.Statutes.BGB.ConsumerGoodsDelivery
import GermanLegalLean.Statutes.BGB.DigitalProductScope
import GermanLegalLean.Statutes.BGB.WorkContracts

namespace GermanLegalLean.BGB.ManufacturedDeliveries

open ConsumerContractScope (Contract)
open DigitalProductScope (Delivery Duty)
open PurchaseObligationsAndLegalDefects (Sale)
open PurchaseRiskAndCosts (RiskCase TransferTime)
open PurchasePriceReductionAndWarranties (BuyerKnowledge)
open PurchaseCureAndDeadlines (Matter)
open WorkContracts (fact gap)

abbrev salesSource := "bgb.650.1.1.purchase-law-applies-to-delivery-of-produced-movables"
abbrev knowledgeSource := "bgb.650.1.2.known-defect-rule-also-applies-to-material-supplied-by-customer"
abbrev supplementSource := "bgb.650.1.3.work-contract-provisions-supplement-non-fungible-goods"
abbrev workExclusionSource := "bgb.650.2.1.digital-production-displaces-work-defect-and-acceptance-rules"
abbrev contentSource := "bgb.650.2.1.1.production-of-digital-content"
abbrev serviceSource := "bgb.650.2.1.2.result-through-a-digital-service"
abbrev carrierSource := "bgb.650.2.1.3.production-of-an-exclusive-physical-carrier"
abbrev workReplacementSource := "bgb.650.2.2.digital-product-rules-replace-the-displaced-work-rules"
abbrev provisionSource := "bgb.650.2.3.provision-replaces-acceptance-in-designated-provisions"
abbrev carrierDeliverySource := "bgb.650.3.1.exclusive-carrier-delivery-displaces-listed-sales-defect-rules"
abbrev salesReplacementSource := "bgb.650.3.2.digital-product-rules-replace-the-displaced-sales-rules"
abbrev mixedWorkSource := "bgb.650.4.1.digital-work-component-is-subject-to-corresponding-exclusion"
abbrev mixedSaleSource := "bgb.650.4.2.digital-sales-component-is-subject-to-corresponding-exclusion"

inductive DigitalLink where
  | none
  | exclusiveContentCarrier (product : String) (legallyExclusive : Evidence)
  | containsOrConnects (product : String) (coveredByThisContract : Evidence)
  | unknown | disputed
  deriving Repr

structure Thing where
  classification : Objects.Classification
  digital : DigitalLink := .unknown
  deriving Repr

def Thing.id (t : Thing) : String := t.classification.subject

def Thing.corporeal (t : Thing) : Guard :=
  let classified := ((Objects.classify t.classification).find? (·.outcome == .thing)).map Branch.guard
  classified.getD (gap Objects.thingSource "Rechtliche Sacheigenschaft des bezeichneten Gegenstands")

def Thing.movable (t : Thing) : Guard := .all [
  t.corporeal,fact salesSource "Die zu liefernde Sache ist beweglich" t.classification.movable]

def Thing.nonFungible (t : Thing) : Guard :=
  .deny (fact Objects.fungibleSource "Die bewegliche Sache wird nach der Verkehrspraxis regelmäßig durch Zahl, Maß oder Gewicht bestimmt"
    t.classification.usuallyDefinedByCountMeasureOrWeight)

inductive Promise where
  | deliverProduced (thing : Thing)
  | produceThing (thing : Thing)
  | produceContent (product : String)
  | produceResultThroughService (product : String)
  | other | unknown | disputed
  deriving Repr

structure Agreement where
  contract : Contract
  asOf : Tick
  subject : String
  promise : Promise := .unknown
  obligationSpecificallyPromised : Evidence := .unknown
  soldUnderJudicialMeasures : Evidence := .unknown
  auction : ConsumerGoodsDelivery.AuctionStatus := .unknown
  deriving Repr

def Agreement.checkout (a : Agreement) : ConsumerContractScope.Facts :=
  { contract := a.contract, asOf := a.asOf }

def Agreement.base (a : Agreement) (source : String) : Guard := .all [
  a.checkout.base,a.checkout.closed,
  .check "Herzustellende Leistung oder Sache ist bezeichnet" !a.subject.isEmpty,
  fact source "Gegenstand des Vertrags ist gerade die bezeichnete Herstellung, Erfolgsleistung oder Lieferung"
    a.obligationSpecificallyPromised,
  fact source "Weitere Wirksamkeitsvoraussetzungen für denselben Vertrag sind geprüft" a.contract.otherwiseEffective]

def Agreement.sales (a : Agreement) : Guard := .all [
  a.base salesSource,
  match a.promise with
  | .deliverProduced t =>
    .all [.check "Herzustellende oder zu erzeugende Sache ist der Vertragsgegenstand" (t.id == a.subject), t.movable]
  | .unknown => gap salesSource "Lieferung einer erst herzustellenden Sache ist festgestellt"
  | .disputed => fact salesSource "Gegenstand der Herstellung und Lieferung ist streitig" .disputed
  | _ => .bottom]

def Agreement.nonFungibleSale (a : Agreement) : Guard := .all [
  a.sales,
  match a.promise with
  | .deliverProduced t => t.nonFungible
  | _ => gap supplementSource "Vertretbarkeit der herzustellenden Sache ist geprüft"]

inductive Supplement where
  | creditorCooperation | followupPeriod | allocableFailure | freeEnding | estimate
  deriving DecidableEq, Repr

def Supplement.section : Supplement → String
  | .creditorCooperation => "642"
  | .followupPeriod => "643"
  | .allocableFailure => "645"
  | .freeEnding => "648"
  | .estimate => "649"

def Agreement.matchesSale (a : Agreement) (s : Sale) : Bool :=
  s.id == a.contract.id && s.seller == a.contract.business && s.buyer == a.contract.customer &&
    s.thing == a.subject && s.conclusion.atTime == a.contract.atTime && s.asOf == a.asOf

def Agreement.consumerFile (a : Agreement) (s : Sale) : ConsumerGoodsDelivery.Facts := {
  sale := s
  roles := a.contract
  movableThing := match a.promise with
    | .deliverProduced t => t.classification.movable
    | _ => .unknown
  soldUnderEnforcementOrOtherJudicialMeasures := a.soldUnderJudicialMeasures
  auction := a.auction
}

def Agreement.determinedRiskSetting (a : Agreement) (r : RiskCase) : PurchaseProductConformity.PurchaseSetting :=
  let consumerLaw := (a.consumerFile r.sale).supplementary
  if r.setting == .disputed || consumerLaw.gaps.any (·.evidence == .disputed) then .disputed
  else if consumerLaw.established then
    if r.setting == .consumerGoodsSale || r.setting == .unknown then .consumerGoodsSale else .disputed
  else if consumerLaw.established false then
    if r.setting == .consumerGoodsSale then .disputed else .other
  else .unknown

def Agreement.riskTime (a : Agreement) (r : RiskCase) : TransferTime :=
  if !(a.matchesSale r.sale) then .disputed
  else if a.nonFungibleSale.established false then .notApplicable
  else if a.nonFungibleSale.established then {r with setting := a.determinedRiskSetting r}.transferTime
  else .unknown

def Agreement.riskTrigger (a : Agreement) (r : RiskCase) : Guard :=
  match a.riskTime r with
  | .known atTime => fact supplementSource
      s!"Zugeordneter maßgeblicher Zeitpunkt nach §§ 446 und 447 ist t={atTime}" .yes
  | .notYet => fact supplementSource "Gefahrübergang ist bis zum Stichtag ausdrücklich ausgeschlossen" .no
  | .notApplicable => .bottom
  | .unknown => gap supplementSource "Maßgeblicher Zeitpunkt nach §§ 446 und 447 ist bestimmt"
  | .disputed => fact supplementSource "Kaufakte oder Zeitpunkt des Gefahrübergangs ist widersprüchlich" .disputed

def Agreement.beforeRiskTrigger (a : Agreement) (r : RiskCase) (e : PerformanceBreach.Occurrence) : Guard := .all [
  a.nonFungibleSale,
  .check "Das geprüfte Ereignis ist bezeichnet und betrifft den Zeitraum des Vertrags" (!e.name.isEmpty && a.contract.atTime ≤ e.atTime),
  e.observed a.asOf "Für die Verweisung maßgebliches Ereignis" [supplementSource],
  match a.riskTime r with
  | .known atTime =>
    if e.atTime == atTime then gap supplementSource "Reihenfolge bei gleicher Zeitmarke von Ereignis und Gefahrübergang"
    else .check "Ereignis liegt vor dem maßgeblichen Gefahrübergang" (e.atTime < atTime)
  | .notYet => fact supplementSource "Belegte vollständige Kaufakte weist bis zum Stichtag noch keinen Gefahrübergang aus" .yes
  | .notApplicable => .bottom
  | .unknown => gap supplementSource "Maßgeblicher Zeitpunkt nach §§ 446 und 447 ist bestimmt"
  | .disputed => fact supplementSource "Kaufakte oder Zeitpunkt des Gefahrübergangs ist widersprüchlich" .disputed]

inductive Portion where
  | entire
  | physical (id : String)
  | digital (id : String)
  deriving DecidableEq, Repr

def Portion.label : Portion → String
  | .entire => "Gesamtleistung"
  | .physical id => "Sachbestandteil " ++ id
  | .digital id => "digitaler Bestandteil " ++ id

structure MaterialOrigin where
  matter : Matter
  material : String
  portion : Portion
  providedByCustomer : Evidence := .unknown
  causedThisDefect : Evidence := .unknown
  deriving Repr

inductive DigitalRoute where
  | producedContent | resultThroughService | producedCarrier | deliveredCarrier
  | connectedManufacture | connectedDelivery
  deriving DecidableEq, Repr

def DigitalRoute.source : DigitalRoute → String
  | .producedContent => contentSource
  | .resultThroughService => serviceSource
  | .producedCarrier => carrierSource
  | .deliveredCarrier => carrierDeliverySource
  | .connectedManufacture => mixedWorkSource
  | .connectedDelivery => mixedSaleSource

def DigitalRoute.forDelivery : DigitalRoute → Bool
  | .deliveredCarrier | .connectedDelivery => true
  | _ => false

def DigitalRoute.forMixed : DigitalRoute → Bool
  | .connectedManufacture | .connectedDelivery => true
  | _ => false

def DigitalLink.exclusiveFor (l : DigitalLink) (carrier : String) (portion : Portion) (source : String) : Guard :=
  match l with
  | .exclusiveContentCarrier product exclusive => .all [
      .check "Ausschließlich getragener Inhalt und geprüfter Leistungsumfang stimmen überein"
        (!product.isEmpty && (portion == .entire || portion == .digital product || portion == .physical carrier)),
      fact source "Der körperliche Datenträger dient ausschließlich genau diesem digitalen Inhalt" exclusive]
  | .unknown => gap source "Ausschließliche Funktion des körperlichen Datenträgers ist festgestellt"
  | .disputed => fact source "Ausschließliche Funktion des körperlichen Datenträgers ist streitig" .disputed
  | _ => .bottom

def DigitalLink.connectedFor (l : DigitalLink) (portion : Portion) (source : String) : Guard :=
  match l with
  | .containsOrConnects product covered => .all [
      .check "Geprüft wird genau der digitale Anteil des bezeichneten Vertrags"
        (!product.isEmpty && portion == .digital product),
      fact source "Sache enthält das Produkt oder ist damit verbunden und der Bestandteil gehört zum konkreten Vertrag" covered]
  | .unknown => gap source "Ein digitaler Vertragsbestandteil der bezeichneten Sache ist zugeordnet"
  | .disputed => fact source "Digitaler Vertragsbestandteil der bezeichneten Sache ist streitig" .disputed
  | _ => .bottom

def Agreement.routeShape (a : Agreement) (route : DigitalRoute) (portion : Portion) : Guard :=
  let productNamed := fun product => Guard.check "Genau das geschuldete digitale Produkt ist Prüfgegenstand"
    (product == a.subject && !product.isEmpty && (portion == .entire || portion == .digital product))
  let thingNamed := fun t : Thing => Guard.all [
    .check "Herzustellende Sache und Vertragsgegenstand stimmen überein" (t.id == a.subject),
    t.corporeal]
  match a.promise,route with
  | .produceContent p,.producedContent | .produceResultThroughService p,.resultThroughService => productNamed p
  | .produceThing t,.producedCarrier => .all [thingNamed t,t.digital.exclusiveFor t.id portion route.source]
  | .deliverProduced t,.deliveredCarrier => .all [thingNamed t,t.digital.exclusiveFor t.id portion route.source]
  | .produceThing t,.connectedManufacture => .all [thingNamed t,t.digital.connectedFor portion route.source]
  | .deliverProduced t,.connectedDelivery => .all [thingNamed t,t.digital.connectedFor portion route.source]
  | .unknown,_ => gap route.source "Art des Herstellungs- oder Liefervertrags"
  | .disputed,_ => fact route.source "Art des Herstellungs- oder Liefervertrags ist streitig" .disputed
  | _,_ => .bottom

def Agreement.digitalRegime (a : Agreement) (route : DigitalRoute) (portion : Portion) : Guard := .all [
  a.base route.source,a.checkout.roles,a.routeShape route portion,
  if route.forDelivery then a.sales else .top]

def Agreement.workExclusion (a : Agreement) (portion : Portion) : Guard :=
  .any ([DigitalRoute.producedContent,.resultThroughService,.producedCarrier,.connectedManufacture].map
    (fun route => a.digitalRegime route portion))

def Agreement.salesExclusion (a : Agreement) (portion : Portion) : Guard :=
  .any ([DigitalRoute.deliveredCarrier,.connectedDelivery].map (fun route => a.digitalRegime route portion))

def Agreement.salesDefectPortion (a : Agreement) (portion : Portion) : Guard :=
  match a.promise with
  | .deliverProduced t => match portion with
    | .entire => match t.digital with
      | .containsOrConnects _ _ =>
        gap knowledgeSource "Der geprüfte Mangel ist dem sachlichen oder digitalen Vertragsbestandteil zugeordnet"
      | _ => .top
    | .physical id => .check "Sachbestandteil ist die konkret bezeichnete herzustellende Sache" (id == t.id)
    | .digital _ => .any [
      t.digital.exclusiveFor t.id portion knowledgeSource,
      t.digital.connectedFor portion knowledgeSource]
  | .unknown => gap knowledgeSource "Lieferpflicht und erfasster Vertragsbestandteil sind bestimmt"
  | .disputed => fact knowledgeSource "Lieferpflicht und erfasster Vertragsbestandteil sind streitig" .disputed
  | _ => .bottom

def Agreement.materialKnowledgeBar (a : Agreement) (m : MaterialOrigin)
    (d : BuyerKnowledge) (portion : Portion) : Guard :=
  let consumer := a.consumerFile d.defect.statutory.sale
  let assessed := {d with defect.statutory := consumer.toStatutoryScope d.defect.statutory}
  .all [
    a.sales,a.salesDefectPortion portion,.deny (a.salesExclusion portion),
    .check "Kenntnisakte und Stoffbefund betreffen denselben Vertrag, dieselbe Sache, denselben Anteil und denselben Mangel"
      (a.matchesSale d.defect.statutory.sale && m.matter == Matter.from d.defect &&
        m.portion == portion && !m.material.isEmpty),
    fact knowledgeSource "Der Besteller hat gerade den bezeichneten Stoff geliefert" m.providedByCustomer,
    fact knowledgeSource "Genau dieser Mangel geht auf den gelieferten Stoff zurück" m.causedThisDefect,
    (PurchasePriceReductionAndWarranties.actualKnowledgeBarRule assessed).guard]

inductive MixedProvisionReading where
  | corresponding (justifiedForThisPortion : Evidence)
  | directOnly | unknown | disputed
  deriving Repr

def MixedProvisionReading.allows : MixedProvisionReading → Guard
  | .corresponding justified => .all [
      .assumed "Auslegungsprofil bezieht die Bereitstellungsmaßgabe auf Mischvertragsanteile"
        true [provisionSource,mixedWorkSource],
      fact provisionSource "Reichweite der Bereitstellungsmaßgabe ist für diesen konkreten Bestandteil festgestellt" justified]
  | .directOnly => .assumed "Auslegungsprofil beschränkt die Bereitstellungsmaßgabe auf die unmittelbar erfassten Fälle"
      false [provisionSource,mixedWorkSource]
  | .unknown => gap mixedWorkSource "Reichweite der entsprechenden Anwendung für den Bereitstellungszeitpunkt"
  | .disputed => fact mixedWorkSource "Reichweite der entsprechenden Bereitstellungsmaßgabe ist streitig" .disputed

structure ProvisionFile where
  context : DigitalProductScope.Context
  duty : Duty
  delivery : Delivery
  completeForThisPortion : Evidence := .unknown
  deriving Repr

def Agreement.productForPortion (a : Agreement) (portion : Portion) : Option String :=
  match portion with
  | .digital product => some product
  | .physical id => match a.promise with
    | .produceThing t | .deliverProduced t => match t.digital with
      | .exclusiveContentCarrier product _ => if t.id == id then some product else none
      | _ => none
    | _ => none
  | .entire => match a.promise with
    | .produceContent product | .produceResultThroughService product => some product
    | .produceThing t | .deliverProduced t => match t.digital with
      | .exclusiveContentCarrier product _ => some product
      | _ => none
    | _ => none

def ProvisionFile.bound (p : ProvisionFile) (a : Agreement) (portion : Portion) : Guard := .all [
  .check "Bereitstellungsakte hat denselben Vertrag, dieselben Beteiligten und dieselbe Bewertungszeit"
    (p.context.contract.id == a.contract.id && p.context.contract.customer == a.contract.customer &&
     p.context.contract.business == a.contract.business && p.context.contract.atTime == a.contract.atTime &&
     p.context.asOf == a.asOf),
  .check "Leistungseinheit gehört zum konkreten digital geprägten Vertragsanteil"
    (a.productForPortion portion == some p.context.product.id &&
      p.duty.ref.contract == a.contract.id && p.duty.ref.product == p.context.product.id),
  p.duty.ref.identified,
  .check "Das konkrete Bereitstellungsereignis ist bezeichnet" !p.delivery.event.name.isEmpty,
  fact provisionSource "Die konkret beurteilte Leistungseinheit ist geschuldet" p.duty.specificallyOwed,
  fact provisionSource "Leistungseinheit und Vergütungs- oder Gefahrenfrage haben denselben sachlichen Umfang"
    p.completeForThisPortion]

def Agreement.provisionSubstitutes (a : Agreement) (route : DigitalRoute) (portion : Portion)
    (p : ProvisionFile) (reading : MixedProvisionReading := .unknown) : Guard := .all [
  a.digitalRegime route portion,
  if route.forDelivery then .bottom else if route.forMixed then reading.allows else .top,
  p.bound a portion,
  match route with
  | .producedContent | .producedCarrier => p.delivery.contentGuard p.context p.duty a.asOf
  | .resultThroughService => p.delivery.serviceGuard p.context p.duty a.asOf
  | _ => p.delivery.provision p.context p.duty a.asOf,
  match p.delivery.quantity with
  | .complete => .top
  | .onlyPart _ => fact provisionSource "Die bezeichnete Leistungseinheit ist nur teilweise bereitgestellt" .no
  | .unknown => gap provisionSource "Vollständigkeit der bezeichneten Leistungseinheit"
  | .disputed => fact provisionSource "Vollständigkeit der bezeichneten Leistungseinheit ist streitig" .disputed]

def Agreement.provisionTime (a : Agreement) (route : DigitalRoute) (portion : Portion)
    (p : ProvisionFile) (reading : MixedProvisionReading := .unknown) : Option Tick :=
  if (a.provisionSubstitutes route portion p reading).established then some p.delivery.event.atTime else none

end GermanLegalLean.BGB.ManufacturedDeliveries
