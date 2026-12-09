import GermanLegalLean.Statutes.BGB.ConsumerContractScope

namespace GermanLegalLean.BGB.DigitalProductScope

open ConsumerContractScope (Contract DataExchange)
open PerformanceBreach (Due Occurrence Record LastAllowed Loss LossKind Expense)

abbrev priceId := "bgb.327.1.1.supply-for-price"
abbrev digitalValueId := "bgb.327.1.2.digital-representation-of-value"
abbrev contentId := "bgb.327.2.1.digital-content"
abbrev dataFunctionId := "bgb.327.2.2.1.digital-data-function"
abbrev interactionId := "bgb.327.2.2.2.shared-data-function"
abbrev personalDataId := "bgb.327.3.1.provided-or-promised-personal-data"
abbrev restrictedUseId := "bgb.327.3.1.restricted-processing-exception"
abbrev bespokeId := "bgb.327.4.1.custom-specification"
abbrev carrierId := "bgb.327.5.1.exclusive-physical-carrier"
abbrev carrierDeliveryId := "bgb.327.5.1.carrier-delivery-excluded"
abbrev ordinaryServiceId := "bgb.327.6.1.1.nondigital-service"
abbrev telecomId := "bgb.327.6.1.2.telecommunications-service"
abbrev interpersonalId := "bgb.327.6.1.2.number-independent-exception"
abbrev treatmentId := "bgb.327.6.1.3.treatment-contract"
abbrev gamblingId := "bgb.327.6.1.4.on-demand-gambling"
abbrev financialId := "bgb.327.6.1.5.financial-service"
abbrev openSoftwareId := "bgb.327.6.1.6.free-open-source-software"
abbrev publicContentId := "bgb.327.6.1.7.public-event-content"
abbrev reuseInformationId := "bgb.327.6.1.8.information-reuse-reference"
abbrev packageId := "bgb.327a.1.1.single-package-contract"
abbrev packagePortionId := "bgb.327a.1.2.digital-package-component"
abbrev linkedId := "bgb.327a.2.1.linked-or-embedded-product"
abbrev linkedPortionId := "bgb.327a.2.2.digital-linked-component"
abbrev essentialGoodsId := "bgb.327a.3.1.sale-of-goods-with-essential-digital-elements"
abbrev sellerDutyId := "bgb.327a.3.2.sellers-digital-obligation-in-doubt"
abbrev dutyId := "bgb.327b.1.1.contracted-digital-provision"
abbrev timelyDemandId := "bgb.327b.2.1.prompt-provision-after-conclusion"
abbrev immediateProvisionId := "bgb.327b.2.1.immediate-performance-authorized"
abbrev contentProvisionId := "bgb.327b.3.1.content-or-suitable-means"
abbrev serviceProvisionId := "bgb.327b.4.1.access-to-digital-service"
abbrev seriesId := "bgb.327b.5.1.each-provision-in-series"
abbrev proofBurdenId := "bgb.327b.6.1.traders-proof-burden"
abbrev terminationId := "bgb.327c.1.1.termination-for-omission"
abbrev expressTimingId := "bgb.327c.1.2.express-agreement-after-demand"
abbrev damagesId := "bgb.327c.2.1.damages-280-and-281"
abbrev expensesId := "bgb.327c.2.1.futile-expenses-284"
abbrev demandReplacementId := "bgb.327c.2.2.demand-replaces-time-limit"
abbrev impossibilityId := "bgb.327c.2.3.impossibility-claims-unaffected"
abbrev refusalId := "bgb.327c.3.1.1.refusal-to-provide"
abbrev predictableId := "bgb.327c.3.1.2.clearly-apparent-future-omission"
abbrev essentialTimeId := "bgb.327c.3.1.3.essential-date-or-period"
abbrev noReminderId := "bgb.327c.3.2.reminder-dispensable"
abbrev terminationEffectsId := "bgb.327c.4.1.termination-and-consequences"
abbrev wholeDamagesEffectsId := "bgb.327c.4.2.whole-performance-damages-effects"
abbrev cumulativeId := "bgb.327c.4.3.damages-and-termination"
abbrev limitationId := "bgb.327c.5.1.limitation-defense"
abbrev endingPackageId := "bgb.327c.6.1.all-package-parts"
abbrev telecomPackageId := "bgb.327c.6.2.no-extension-to-telecom-package"
abbrev endingLinkedId := "bgb.327c.7.1.all-linked-contract-parts"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]
private def absent (source label : String) (value : Evidence) : Guard := .deny (fact source label value)
private def openFact (source label : String) : Guard := fact source label .unknown

inductive Price where
  | monetary | digitallyRepresentedValue | noPrice | unknown | disputed
  deriving BEq, Repr

def Price.hasPrice : Price → Guard
  | .monetary => fact priceId "Verbraucher schuldet einen Geldpreis für die bezeichnete Bereitstellung oder das Paket" .yes
  | .digitallyRepresentedValue => fact digitalValueId "Verbraucher schuldet eine digitale Darstellung eines Werts als Preis" .yes
  | .noPrice => fact priceId "Verbraucher schuldet einen Preis" .no
  | .unknown => openFact priceId "Verbraucher schuldet einen Preis"
  | .disputed => fact priceId "Preiseinstufung im bezeichneten Vertrag ist widersprüchlich" .disputed

structure DigitalContent where
  createdInDigitalForm : Evidence := .unknown
  suppliedInDigitalForm : Evidence := .unknown
  deriving Repr

/-- Die Felder beurteilen die geschuldeten Funktionen. Ob der Verbraucher sie tatsächlich benutzen kann,
    wird erst bei der Bereitstellung geprüft. -/
structure DigitalService where
  enablesCreation : Evidence := .unknown
  enablesProcessing : Evidence := .unknown
  enablesStorage : Evidence := .unknown
  enablesAccess : Evidence := .unknown
  enablesSharing : Evidence := .unknown
  enablesOtherInteraction : Evidence := .unknown
  userUploadedOrCreatedDigitalData : Evidence := .unknown
  deriving Repr

inductive ProductKind where
  | content (description : DigitalContent) | service (description : DigitalService)
  | ordinaryService (usesDigitalMeans : Evidence) | other | unknown | disputed
  deriving Repr

def ProductKind.digitalContent (kind : ProductKind) : Guard :=
  match kind with
  | .content description => .all [fact contentId "Vertragsgegenstand sind in digitaler Form erstellte Daten" description.createdInDigitalForm,
      fact contentId "Die vertragsgegenständlichen Daten sollen in digitaler Form bereitgestellt werden" description.suppliedInDigitalForm]
  | .unknown => openFact contentId "Vertragsgegenstand ist digitaler Inhalt"
  | .disputed => fact contentId "Angaben zur Art des Produkts sind widersprüchlich" .disputed
  | _ => .bottom

def ProductKind.dataFunction : ProductKind → Guard
  | .service description => .any [fact dataFunctionId "Dienst ermöglicht dem Verbraucher die Erstellung digitaler Daten" description.enablesCreation,
      fact dataFunctionId "Dienst ermöglicht dem Verbraucher die Verarbeitung digitaler Daten" description.enablesProcessing,
      fact dataFunctionId "Dienst ermöglicht dem Verbraucher die Speicherung digitaler Daten" description.enablesStorage,
      fact dataFunctionId "Dienst ermöglicht dem Verbraucher den Zugang zu digitalen Daten" description.enablesAccess]
  | .unknown => openFact dataFunctionId "Eine Datenfunktion dieser digitalen Dienstleistung ist festgestellt"
  | .disputed => fact dataFunctionId "Angaben zur Art des Produkts sind widersprüchlich" .disputed
  | _ => .bottom

def ProductKind.interactionFunction : ProductKind → Guard
  | .service description => .all [fact interactionId "Daten wurden durch den Verbraucher oder andere Nutzer des Dienstes digital hochgeladen oder erstellt"
      description.userUploadedOrCreatedDigitalData,
      .any [fact interactionId "Dienst ermöglicht die gemeinsame Nutzung solcher Daten" description.enablesSharing,
        fact interactionId "Dienst ermöglicht sonstige Interaktion mit solchen Daten" description.enablesOtherInteraction]]
  | .unknown => openFact interactionId "Eine gemeinsame Datenfunktion dieser digitalen Dienstleistung ist festgestellt"
  | .disputed => fact interactionId "Angaben zur Art des Produkts sind widersprüchlich" .disputed
  | _ => .bottom

def ProductKind.digitalService (kind : ProductKind) : Guard := .any [kind.dataFunction, kind.interactionFunction]
def ProductKind.digital (kind : ProductKind) : Guard := .any [kind.digitalContent, kind.digitalService]

def ProductKind.ordinary : ProductKind → Guard
  | .ordinaryService _ => fact ordinaryServiceId "Vertragsgegenstand ist eine andere als digitale Dienstleistung; auch digitale Hilfsmittel ändern dies nicht" .yes
  | .unknown => openFact ordinaryServiceId "Vertragsgegenstand ist eine andere als digitale Dienstleistung"
  | .disputed => fact ordinaryServiceId "Art der Dienstleistung ist widersprüchlich" .disputed
  | _ => .bottom

inductive TelecomKind where
  | numberIndependentInterpersonal | otherTelecom | notTelecom | unknown | disputed
  deriving BEq, Repr

def TelecomKind.isTelecom (kind : TelecomKind) (source : String) : Guard :=
  fact source "Telekommunikationsdienst nach § 3 Nummer 61 TKG rechtlich eingeordnet" (match kind with
    | .numberIndependentInterpersonal | .otherTelecom => .yes
    | .notTelecom => .no | .unknown => .unknown | .disputed => .disputed)

def TelecomKind.isNumberIndependent (kind : TelecomKind) : Guard :=
  fact interpersonalId "Nummernunabhängiger interpersoneller Telekommunikationsdienst nach § 3 Nummer 40 TKG"
    (match kind with
    | .numberIndependentInterpersonal => .yes | .otherTelecom | .notTelecom => .no
    | .unknown => .unknown | .disputed => .disputed)

def TelecomKind.excluded (kind : TelecomKind) : Guard :=
  .all [kind.isTelecom telecomId, .deny kind.isNumberIndependent]

structure Gambling where
  gamblingService : Evidence := .unknown
  requiresMonetaryStake : Evidence := .unknown
  individuallyRequestedViaCommunications : Evidence := .unknown
  deriving Repr

def Gambling.excluded (f : Gambling) : Guard :=
  .all [fact gamblingId "Vertragsgegenstand ist eine Glücksspieldienstleistung" f.gamblingService,
    fact gamblingId "Dienst erfordert einen geldwerten Einsatz" f.requiresMonetaryStake,
    fact gamblingId "Dienst wird über Kommunikationstechnologien auf individuellen Abruf erbracht" f.individuallyRequestedViaCommunications]

inductive OpenSoftwareDataUse where
  | noPersonalDataProcessed | solelyToImproveOfferedSoftware | atLeastOneOtherPurpose | unknown | disputed
  deriving Repr

structure OpenSoftware where
  provisionOfSoftware : Evidence := .unknown
  offeredUnderFreeAndOpenSourceLicense : Evidence := .unknown
  use : OpenSoftwareDataUse := .unknown
  deriving Repr

def OpenSoftware.excluded (f : OpenSoftware) (price : Price) : Guard :=
  .all [fact openSoftwareId "Vertrag hat die Bereitstellung von Software zum Gegenstand" f.provisionOfSoftware,
    .deny price.hasPrice,
    fact openSoftwareId "Unternehmer bietet die Software im Rahmen einer freien und quelloffenen Lizenz an" f.offeredUnderFreeAndOpenSourceLicense,
    fact openSoftwareId "Keine Verarbeitung oder ausschließliche Verarbeitung überlassener Daten durch den Unternehmer zur Verbesserung von Sicherheit, Kompatibilität oder Interoperabilität der angebotenen Software"
      (match f.use with
      | .noPersonalDataProcessed | .solelyToImproveOfferedSoftware => .yes
      | .atLeastOneOtherPurpose => .no | .unknown => .unknown | .disputed => .disputed)]

structure PublicContent where
  toThePublic : Evidence := .unknown
  signalTransmission : Evidence := .unknown
  partOfPerformanceOrEvent : Evidence := .unknown
  deriving Repr

def PublicContent.excluded (f : PublicContent) (kind : ProductKind) : Guard :=
  .all [kind.digitalContent, fact publicContentId "Der konkrete Inhalt wird der Öffentlichkeit zugänglich gemacht" f.toThePublic,
    absent publicContentId "Öffentliche Zugänglichmachung geschieht durch Signalübermittlung" f.signalTransmission,
    fact publicContentId "Zugänglichmachung ist Teil einer Darbietung oder Veranstaltung" f.partOfPerformanceOrEvent]

structure Exclusions where
  telecommunications : TelecomKind := .unknown
  treatmentUnder630a : Evidence := .unknown
  gambling : Gambling := {}
  financialService : Evidence := .unknown
  software : OpenSoftware := {}
  publicEvent : PublicContent := {}
  /-- Fallbezogene rechtliche Zuordnung zu § 327 Abs. 6 Nr. 8 mit der dort namentlich genannten Referenz. -/
  informationWithinReferencedIwg : Evidence := .unknown
  deriving Repr

def Exclusions.ordinary (f : Exclusions) (kind : ProductKind) (price : Price) : List (String × Guard) :=
  [(ordinaryServiceId, kind.ordinary), (telecomId, f.telecommunications.excluded),
   (treatmentId, fact treatmentId "Bezeichnete Dienstleistung ist Gegenstand eines Behandlungsvertrags nach § 630a" f.treatmentUnder630a),
   (gamblingId, f.gambling.excluded), (financialId, fact financialId "Bezeichnete Dienstleistung ist eine Finanzdienstleistung" f.financialService),
   (openSoftwareId, f.software.excluded price), (publicContentId, f.publicEvent.excluded kind),
   (reuseInformationId, fact reuseInformationId "Versprochene Information unterfällt der ausdrücklich bezeichneten IWG-Verweisung in § 327 Absatz 6 Nummer 8" f.informationWithinReferencedIwg)]

inductive Carrier where
  | noPhysicalCarrier | carriesOnlyThisContent | independentFunctions | unknown | disputed
  deriving Repr

def Carrier.exclusive (carrier : Carrier) (kind : ProductKind) : Guard :=
  .all [kind.digitalContent, fact carrierId "Körperlicher Datenträger trägt gerade den geschuldeten digitalen Inhalt und dient ausschließlich als dessen Träger"
    (match carrier with
    | .carriesOnlyThisContent => .yes | .noPhysicalCarrier | .independentFunctions => .no
    | .unknown => .unknown | .disputed => .disputed)]

structure Product where
  id : String
  kind : ProductKind := .unknown
  objectOfPromisedSupplyByTrader : Evidence := .unknown
  developedToConsumersSpecifications : Evidence := .unknown
  carrier : Carrier := .unknown
  deriving Repr

inductive Transition where
  | contractFrom2022 | earlierContract (contractedProvisionFrom2022 : Evidence) | unknown | disputed
  deriving Repr

def Transition.guard : Transition → Guard
  | .contractFrom2022 => fact priceId "Vertrag fällt nach Art. 229 § 57 Absatz 1 EGBGB in den seit Januar 2022 anwendbaren Rechtszweig" .yes
  | .earlierContract provision => fact priceId "Bei Altvertrag erfolgt die vertragsgegenständliche Bereitstellung ab dem 1. Januar 2022 (Art. 229 § 57 Absatz 2 EGBGB)" provision
  | .unknown => openFact priceId "Übergangsrecht des Art. 229 § 57 EGBGB für diesen Vertrag und Bereitstellungsgegenstand"
  | .disputed => fact priceId "Befunde zum Übergangsrecht des Art. 229 § 57 EGBGB sind widersprüchlich" .disputed

inductive OtherKind where
  | thing | service (telecom : TelecomKind) | unknown | disputed
  deriving Repr

structure OtherPart where
  id : String
  kind : OtherKind := .unknown
  interestWithoutDigitalProduct : Evidence := .unknown
  deriving Repr

def OtherPart.kindGuard (part : OtherPart) : Guard :=
  fact packageId s!"Bestandteil {part.id} enthält andere Sache oder andere Dienstleistung"
    (match part.kind with | .thing | .service _ => .yes | .unknown => .unknown | .disputed => .disputed)

def OtherPart.telecomGuard (part : OtherPart) : Guard :=
  match part.kind with
  | .thing => .bottom
  | .service telecom => telecom.isTelecom telecomPackageId
  | .unknown => openFact telecomPackageId s!"Anderer Bestandteil {part.id} ist ein Telekommunikationsdienst"
  | .disputed => fact telecomPackageId s!"Klassifizierung von {part.id} ist widersprüchlich" .disputed

structure PackageArrangement where
  singleContractBetweenSameParties : Evidence := .unknown
  otherParts : List OtherPart := []
  partsComplete : Evidence := .unknown
  deriving Repr

def PackageArrangement.identified (p : PackageArrangement) (product : String) : Guard :=
  .all [.check "Paket enthält eindeutig bezeichnete andere Bestandteile"
      (p.otherParts.all (fun part => !part.id.isEmpty && part.id != product) && decide (p.otherParts.map OtherPart.id).Nodup),
    fact packageId "Digitales Produkt und andere Leistung stehen in einem Vertrag zwischen denselben Parteien" p.singleContractBetweenSameParties]

def PackageArrangement.qualifies (p : PackageArrangement) (product : String) : Guard :=
  .all [p.identified product, .any (p.otherParts.map OtherPart.kindGuard ++
    [.all [absent packageId "Aufstellung der Bestandteile ist vollständig" p.partsComplete,
      openFact packageId "Weiterer zu einem Paket gehöriger Vertragsbestandteil"]])]

inductive LinkKind where
  | contained | connected
  deriving Repr

structure LinkedThing where
  id : String
  relation : LinkKind
  contractIsSaleOfGoods : Evidence := .unknown
  thingCanFunctionWithoutProduct : Evidence := .unknown
  whichDigitalSupplySellerOwesIsInDoubt : Evidence := .unknown
  thingAlsoCoveredByThisContract : Evidence := .unknown
  ordinaryUsePreventedByThisOmission : Evidence := .unknown
  deriving Repr

inductive Link where
  | independent | linked (thing : LinkedThing) | unknown | disputed
  deriving Repr

def Link.described (link : Link) (product : String) : Guard :=
  match link with
  | .linked thing => .check "Sache und verbundenes oder enthaltenes Digitalprodukt sind gesondert bezeichnet"
      (!thing.id.isEmpty && thing.id != product)
  | .independent => .bottom
  | .unknown => openFact linkedId "Rechtlich erhebliche Verbindung zu einer Sache"
  | .disputed => fact linkedId "Verbindung zwischen Sache und digitalem Bestandteil ist widersprüchlich" .disputed

def Link.underThisContract (link : Link) (product : String) : Guard :=
  match link with
  | .linked thing => .all [link.described product,
      fact linkedId s!"Sache {thing.id} und die digitale Bereitstellung gehören zum selben betroffenen Vertrag"
        thing.thingAlsoCoveredByThisContract]
  | _ => link.described product

def Link.essentialGoods (link : Link) (product : String) : Guard :=
  match link with
  | .linked thing => .all [link.underThisContract product,
      fact essentialGoodsId "Gegenstand ist ein Kaufvertrag über die bezeichnete Ware" thing.contractIsSaleOfGoods,
      absent essentialGoodsId "Ware kann ihre Funktionen ohne das enthaltene oder verbundene digitale Produkt erfüllen" thing.thingCanFunctionWithoutProduct]
  | .independent => .bottom
  | .unknown => openFact essentialGoodsId "Kauf einer Ware, die ohne den digitalen Bestandteil ihre Funktionen nicht erfüllen kann"
  | .disputed => fact essentialGoodsId "Zuordnung einer Ware mit digitalem Element ist widersprüchlich" .disputed

structure Context where
  contract : Contract
  asOf : Tick
  product : Product
  price : Price := .unknown
  data : DataExchange := {}
  transition : Transition := .unknown
  exceptions : Exclusions := {}
  bundle : PackageArrangement := {}
  linked : Link := .unknown
  deriving Repr

def Context.contractBasis (f : Context) : Guard :=
  let checkout : ConsumerContractScope.Facts := { asOf := f.asOf, contract := f.contract }
  .all [checkout.base, checkout.roles, checkout.closed,
    fact priceId "Sonstige Wirksamkeitsvoraussetzungen des konkreten Vertrags sind außerhalb dieses Pakets geklärt" f.contract.otherwiseEffective,
    f.transition.guard, .check "Digitales Produkt oder digitaler Leistungsbestandteil ist identifiziert" !f.product.id.isEmpty]

def Context.exclusionCandidates (f : Context) : List (String × Guard) :=
  f.exceptions.ordinary f.product.kind f.price

def Context.personalDataSuppliedOrPromised (f : Context) : Guard :=
  .any [fact personalDataId "Verbraucher stellt personenbezogene Daten dem Unternehmer bereit" f.data.suppliedPersonalData,
    fact personalDataId "Verbraucher hat sich zur Bereitstellung personenbezogener Daten verpflichtet" f.data.promisedPersonalData]

def Context.personalDataBasis (f : Context) : Guard :=
  .all [f.personalDataSuppliedOrPromised, .deny f.data.exemptUse]

def Context.candidate (f : Context) : Guard :=
  .all [f.contractBasis, f.product.kind.digital,
    .any [f.price.hasPrice, f.personalDataBasis]]

def Context.carrier (f : Context) : Guard := f.product.carrier.exclusive f.product.kind

def Context.generalScope (f : Context) : Guard :=
  .all [f.candidate,
    fact priceId "Vertragsgegenstand ist die Bereitstellung dieses digitalen Produkts durch den Unternehmer" f.product.objectOfPromisedSupplyByTrader,
    .deny (.any (f.exclusionCandidates.map Prod.snd)),
    .any [f.carrier, .deny (f.linked.essentialGoods f.product.id)]]

def Context.sellerDutyInDoubt (f : Context) : Guard :=
  match f.linked with
  | .linked thing => .all [f.contractBasis, f.product.kind.digital, f.linked.essentialGoods f.product.id, .deny f.carrier,
      fact sellerDutyId "Rechtzeitig abgeschlossener Kaufvertrag nach Art. 229 § 58 EGBGB"
        (match f.transition with
        | .contractFrom2022 => .yes | .earlierContract _ => .no | .unknown => .unknown | .disputed => .disputed),
      fact sellerDutyId "Die Reichweite der im Kauf übernommenen digitalen Bereitstellungspflicht ist nach Vertragsauslegung zweifelhaft"
        thing.whichDigitalSupplySellerOwesIsInDoubt]
  | .independent => .bottom
  | .unknown => openFact sellerDutyId "Ware und zweifelhafter Umfang ihrer digitalen Verkäuferpflicht"
  | .disputed => fact sellerDutyId "Zuordnung der leistungsbestimmenden Sache ist widersprüchlich" .disputed

def Context.deliveryScope (f : Context) : Guard := .all [f.generalScope, .deny f.carrier]

inductive ProvisionTiming where
  | agreed (due : Due) | noAgreement (dueAfterConclusion : Due) | unknown | disputed
  deriving Repr

def ProvisionTiming.agreementMissing : ProvisionTiming → Guard
  | .agreed _ => fact timelyDemandId "Vertrag enthält eine Zeitbestimmung für genau diese Bereitstellung" .no
  | .noAgreement _ => fact timelyDemandId "Vertrag enthält keine Zeitbestimmung für genau diese Bereitstellung" .yes
  | .unknown => openFact timelyDemandId "Es fehlt eine vertragliche Zeitbestimmung für diese Bereitstellung"
  | .disputed => fact timelyDemandId "Zeitabrede für diese Bereitstellung ist widersprüchlich" .disputed

def ProvisionTiming.whenDue (timing : ProvisionTiming) (concludedAt : Tick) (checkDue : Tick → Guard) : Guard :=
  match timing with
  | .agreed due | .noAgreement due => due.apply "Bereitstellungspflicht" (fun dueAt =>
      .all [.check "Rechtlich bestimmter Fälligkeitsbeginn liegt nicht vor Vertragsschluss" (concludedAt ≤ dueAt), checkDue dueAt])
  | .unknown => openFact dutyId "Fälligkeit und Durchsetzbarkeit der bezeichneten Bereitstellung"
  | .disputed => fact dutyId "Fälligkeitsangaben der bezeichneten Bereitstellung sind widersprüchlich" .disputed

structure UnitRef where
  contract : String
  product : String
  item : String
  series : Option String := none
  deriving BEq, Repr

def UnitRef.identified (ref : UnitRef) : Guard :=
  .check "Vertrag, Digitalprodukt, einzelne Bereitstellung und gegebenenfalls Reihe sind bezeichnet"
    (!ref.contract.isEmpty && !ref.product.isEmpty && !ref.item.isEmpty && (ref.series.all fun id => !id.isEmpty))

structure Duty where
  ref : UnitRef
  specificallyOwed : Evidence := .unknown
  timing : ProvisionTiming := .unknown
  deriving Repr

def Duty.scope (duty : Duty) (f : Context) : Guard :=
  .all [f.deliveryScope, duty.ref.identified,
    .check "Bereitstellung betrifft genau den untersuchten Vertrag und digitalen Leistungsbestandteil"
      (duty.ref.contract == f.contract.id && duty.ref.product == f.product.id),
    fact dutyId "Unternehmer schuldet genau die bezeichnete Bereitstellung" duty.specificallyOwed]

def Duty.dueBy (duty : Duty) (f : Context) (t : Tick) : Guard :=
  duty.timing.whenDue f.contract.atTime fun dueAt => .check s!"Bereitstellung war ab t={dueAt} und spätestens bei t={t} fällig" (dueAt ≤ t)

inductive RecipientPlace where
  | directlyTo (consumer : String)
  | facility (id : String) (designatedByThisConsumerForDelivery : Evidence)
  | other | unknown | disputed
  deriving Repr

def RecipientPlace.accessFor (place : RecipientPlace) (consumer source : String) : Guard :=
  match place with
  | .directlyTo recipient => .check "Unmittelbare Bereitstellung an den Verbraucher des bezeichneten Vertrags" (recipient == consumer)
  | .facility id selected => .all [.check "Bestimmte Einrichtung ist bezeichnet" !id.isEmpty,
      fact source "Einrichtung ist gerade von diesem Verbraucher für die Bereitstellung bestimmt" selected]
  | .other => .bottom
  | .unknown => openFact source "Bereitstellung an den Verbraucher oder eine von ihm bestimmte Einrichtung"
  | .disputed => fact source "Ort der Bereitstellung ist widersprüchlich" .disputed

structure Availability where
  madeAvailable : Evidence := .unknown
  madeAccessible : Evidence := .unknown
  deriving Repr

def Availability.contentAvailable (availability : Availability) : Guard :=
  .any [fact contentProvisionId "Inhalt oder geeignete Mittel wurden zur Verfügung gestellt" availability.madeAvailable,
    fact contentProvisionId "Inhalt oder geeignete Mittel wurden zugänglich gemacht" availability.madeAccessible]

inductive PerformanceProvided where
  | content (availability : Availability)
  | accessTool (suitable : Evidence) (availability : Availability)
  | downloadTool (suitable : Evidence) (availability : Availability)
  | accessibleService (actuallyAccessible : Evidence)
  | other | unknown | disputed
  deriving Repr

def PerformanceProvided.contentGuard : PerformanceProvided → Guard
  | .content availability => availability.contentAvailable
  | .accessTool suitable availability => .all [fact contentProvisionId "Mittel gewährt geeigneten Zugang zum konkreten Inhalt" suitable,
      availability.contentAvailable]
  | .downloadTool suitable availability => .all [fact contentProvisionId "Mittel ermöglicht geeignetes Herunterladen des konkreten Inhalts" suitable,
      availability.contentAvailable]
  | .unknown => openFact contentProvisionId "Inhalt oder Zugangs-/Downloadmittel wurde bereitgestellt"
  | .disputed => fact contentProvisionId "Angaben zum Inhalt oder Zugangs-/Downloadmittel sind widersprüchlich" .disputed
  | _ => .bottom

def PerformanceProvided.serviceGuard : PerformanceProvided → Guard
  | .accessibleService accessible => fact serviceProvisionId "Die konkrete digitale Dienstleistung selbst wurde dem Verbraucher zugänglich gemacht" accessible
  | .unknown => openFact serviceProvisionId "Die Dienstleistung selbst wurde zugänglich gemacht"
  | .disputed => fact serviceProvisionId "Angaben zur Zugänglichkeit der Dienstleistung sind widersprüchlich" .disputed
  | _ => .bottom

inductive Quantity where
  | complete | onlyPart (rightfullyRejected : Evidence) | unknown | disputed
  deriving Repr

def Quantity.precludesTotalOmission : Quantity → Guard
  | .complete => .top
  | .onlyPart rejected => absent terminationId "Verbraucher durfte die quantitative Teilleistung zurückweisen und hat dies getan" rejected
  | .unknown => openFact terminationId "Bereitstellung oder für den Mangelpfad erhebliche Teilleistung steht fest"
  | .disputed => fact terminationId "Umfang der bereitgestellten Leistung ist widersprüchlich" .disputed

def Quantity.partial : Quantity → Guard
  | .onlyPart rejected => absent terminationId "Quantitative Teilleistung wurde wirksam zurückgewiesen" rejected
  | .complete => .bottom
  | .unknown => openFact terminationId "Quantitative Teilleistung liegt vor"
  | .disputed => fact terminationId "Umfang der bereitgestellten Leistung ist widersprüchlich" .disputed

structure Delivery where
  event : Occurrence
  ref : UnitRef
  attributedToTrader : Evidence := .unknown
  recipient : RecipientPlace := .unknown
  provided : PerformanceProvided := .unknown
  quantity : Quantity := .unknown
  deriving Repr

def Delivery.by (event : Delivery) (f : Context) (duty : Duty) (cutoff : Tick) (source : String) : Guard :=
  .all [.check "Leistungsereignis gehört zu genau dieser Bereitstellung" (event.ref == duty.ref),
    .check "Bereitstellung ist nach oder bei Vertragsschluss erfolgt" (f.contract.atTime ≤ event.event.atTime),
    event.event.observed cutoff "Bereitstellungsereignis" [source],
    fact source "Bereitstellung ist dem vertraglich verpflichteten Unternehmer zuzurechnen" event.attributedToTrader,
    event.recipient.accessFor f.contract.customer source]

def Delivery.contentGuard (event : Delivery) (f : Context) (duty : Duty) (cutoff : Tick) : Guard :=
  .all [f.product.kind.digitalContent, event.by f duty cutoff contentProvisionId, event.provided.contentGuard]

def Delivery.serviceGuard (event : Delivery) (f : Context) (duty : Duty) (cutoff : Tick) : Guard :=
  .all [f.product.kind.digitalService, event.by f duty cutoff serviceProvisionId, event.provided.serviceGuard]

def Delivery.provision (event : Delivery) (f : Context) (duty : Duty) (cutoff : Tick) : Guard :=
  .any [event.contentGuard f duty cutoff, event.serviceGuard f duty cutoff]

structure DeliveryHistory where
  events : List Delivery := []
  /-- Vollständigkeitsbeleg für die abgefragte Bereitstellung bis zu einem bestimmten Zeitpunkt. -/
  checkedThrough : Option Tick := none
  scopeComplete : Evidence := .unknown
  deriving Repr

def DeliveryHistory.knownBy (history : DeliveryHistory) (f : Context) (cutoff : Tick)
    (qualifies : Delivery → Guard) : Guard :=
  let other := match history.checkedThrough with
    | some through =>
      if cutoff ≤ through && through ≤ f.asOf then
        .all [absent dutyId s!"Alle dieser Einzelpflicht zugeordneten tatsächlichen Vorgänge bis t={through} sind geprüft" history.scopeComplete,
          openFact dutyId "Weitere Bereitstellung gerade dieser Einzelpflicht bleibt offen"]
      else openFact dutyId s!"Vollständiger Bereitstellungsbefund zum Bezugspunkt t={cutoff}"
    | none => openFact dutyId s!"Vollständiger Bereitstellungsbefund zum Bezugspunkt t={cutoff}"
  .all [.check "Bereitstellung wird höchstens bis zum Bewertungszeitpunkt geprüft" (cutoff ≤ f.asOf),
    .any (history.events.map qualifies ++ [other])]

def DeliveryHistory.significantDeliveryBy (history : DeliveryHistory) (f : Context) (duty : Duty) (cutoff : Tick) : Guard :=
  history.knownBy f cutoff fun event => .all [event.provision f duty cutoff, event.quantity.precludesTotalOmission]

structure ConsumerNotice where
  event : Occurrence
  ref : UnitRef
  fromParty : String
  toParty : String
  legallyEffectiveReceipt : Evidence := .unknown
  deriving Repr

def ConsumerNotice.received (notice : ConsumerNotice) (f : Context) (duty : Duty) (cutoff : Tick) (source : String) : Guard :=
  .all [.check "Erklärung ist an den Unternehmer der bezeichneten Einzelpflicht gerichtet"
      (notice.ref == duty.ref && notice.fromParty == f.contract.customer && notice.toParty == f.contract.business),
    .check "Zugang liegt bei oder nach Vertragsschluss" (f.contract.atTime ≤ notice.event.atTime),
    notice.event.observed cutoff "Erklärung ist zugegangen" [source],
    fact source "Zugang dieser bestimmten Erklärung ist rechtlich wirksam" notice.legallyEffectiveReceipt]

structure Demand where
  notice : ConsumerNotice
  asksForThisProvision : Evidence := .unknown
  lastPrompt : LastAllowed := {}
  deriving Repr

def Demand.valid (demand : Demand) (f : Context) (duty : Duty) (cutoff : Tick) : Guard :=
  .all [demand.notice.received f duty cutoff terminationId,
    duty.dueBy f demand.notice.event.atTime,
    fact terminationId "Verbraucher fordert den Unternehmer zur konkreten fälligen Bereitstellung auf" demand.asksForThisProvision]

structure NewTiming where
  agreement : Occurrence
  ref : UnitRef
  bothContractPartiesAgreed : Evidence := .unknown
  agreedExpressly : Evidence := .unknown
  effectiveForThisDemand : Evidence := .unknown
  lastAllowed : LastAllowed := {}
  deriving Repr

def NewTiming.applies (change : NewTiming) (demand : Demand) (duty : Duty) (cutoff : Tick) : Guard :=
  .all [.check "Geänderte Zeit gilt genau für diese Bereitstellung ab Aufforderung" (change.ref == duty.ref && demand.notice.event.atTime ≤ change.agreement.atTime),
    change.agreement.observed cutoff "Abrede über andere Bereitstellungszeit" [expressTimingId],
    fact expressTimingId "Verbraucher und Unternehmer haben die Zeit gemeinsam vereinbart" change.bothContractPartiesAgreed,
    fact expressTimingId "Die neue Zeit ist ausdrücklich vereinbart worden" change.agreedExpressly,
    fact expressTimingId "Die ausdrückliche Vereinbarung bestimmt rechtlich die Zeit für diese Aufforderung" change.effectiveForThisDemand]

structure Refusal where
  event : Occurrence
  ref : UnitRef
  refusalOfThisProvisionByTrader : Evidence := .unknown
  deriving Repr

def Refusal.qualifies (refusal : Refusal) (f : Context) (duty : Duty) (cutoff : Tick) : Guard :=
  .all [.check "Verweigerung betrifft diese Bereitstellung nach Vertragsschluss"
      (refusal.ref == duty.ref && f.contract.atTime ≤ refusal.event.atTime),
    refusal.event.observed cutoff "Verweigerung des Unternehmers" [refusalId],
    fact refusalId "Unternehmer hat die bezeichnete Bereitstellung verweigert" refusal.refusalOfThisProvisionByTrader]

structure ApparentOmission where
  event : Occurrence
  ref : UnitRef
  clearlyForeseeableFromCircumstances : Evidence := .unknown
  deriving Repr

def ApparentOmission.qualifies (prediction : ApparentOmission) (f : Context) (duty : Duty) (cutoff : Tick) : Guard :=
  .all [.check "Erkennbare Umstände betreffen diese Bereitstellung und den Vertragszeitraum"
      (prediction.ref == duty.ref && f.contract.atTime ≤ prediction.event.atTime),
    prediction.event.observed cutoff "Einschlägige Umstände der Nichtbereitstellung" [predictableId],
    fact predictableId "Aus den Umständen ist eindeutig erkennbar, dass nicht bereitgestellt werden wird"
      prediction.clearlyForeseeableFromCircumstances]

structure EssentialTime where
  ref : UnitRef
  dateOrPeriodLast : LastAllowed := {}
  materialityAgreed : Evidence := .unknown
  clearlyApparentFromCircumstancesAtConclusion : Evidence := .unknown
  deriving Repr

def EssentialTime.material (timing : EssentialTime) (duty : Duty) : Guard :=
  .all [.check "Termin oder Frist ist genau dieser Bereitstellung zugeordnet" (timing.ref == duty.ref),
    .any [fact essentialTimeId "Termintreue war für den Verbraucher wesentlich und dies war vereinbart" timing.materialityAgreed,
      fact essentialTimeId "Wesentlichkeit für den Verbraucher war für den Unternehmer aus eindeutig erkennbaren Begleitumständen des Vertragsschlusses erkennbar"
        timing.clearlyApparentFromCircumstancesAtConclusion]]

structure NonSupply where
  demand : Record Demand := {}
  timingChange : Record NewTiming := {}
  refusal : Record Refusal := {}
  prediction : Record ApparentOmission := {}
  essential : Record EssentialTime := {}
  rightSurvivesLaterDelivery : Evidence := .unknown
  deriving Repr

structure Limitation where
  ordinaryPeriodElapsed : Evidence := .unknown
  legallyRelevantAlternativeUnder218 : Evidence := .unknown
  traderReliesOnLimitation : Evidence := .unknown
  deriving Repr

def Limitation.bar (limitation : Limitation) : Guard :=
  .all [fact limitationId "Unternehmer beruft sich zum Bewertungszeitpunkt darauf" limitation.traderReliesOnLimitation,
    .any [fact limitationId "Anspruch der bezeichneten Bereitstellung ist am rechtlich erheblichen Zeitpunkt verjährt"
      limitation.ordinaryPeriodElapsed,
      fact limitationId "Rechtlich gleichgestellter hypothetischer Verjährungsfall nach § 218 Absatz 1 Satz 2 ist einschlägig"
        limitation.legallyRelevantAlternativeUnder218]]

structure TerminationDeclaration where
  notice : ConsumerNotice
  expressesDecisionToTerminate : Evidence := .unknown
  requiredParticipantsCovered : Evidence := .unknown
  deriving Repr

structure Compensation where
  responsibleForOmission : Evidence := .unknown
  loss : Loss := {}
  lossTimingConsistentWithNonSupply : Evidence := .unknown
  defaultUnder286ForThisLoss : Evidence := .unknown
  expense : Option Expense := none
  wholePerformanceClaim : Record ConsumerNotice := {}
  correspondsToEntirePerformance : Evidence := .unknown
  deriving Repr

structure Facts where
  context : Context
  duty : Duty
  delivery : DeliveryHistory := {}
  nonSupply : NonSupply := {}
  limitation : Limitation := {}
  termination : Record TerminationDeclaration := {}
  compensation : Compensation := {}
  deriving Repr

def Facts.receivedPreclusivePerformanceBy (f : Facts) (cutoff : Tick) : Guard :=
  f.delivery.significantDeliveryBy f.context f.duty cutoff

def Facts.nonSupplyAt (f : Facts) (cutoff : Tick) : Guard :=
  .deny (f.receivedPreclusivePerformanceBy cutoff)

def Facts.missedBy (f : Facts) (deadline : LastAllowed) (start cutoff : Tick) (source label : String) : Guard :=
  .all [deadline.passed start cutoff label [source],
    match deadline.last with
    | some last => f.nonSupplyAt last
    | none => openFact source "Bereitstellungsstand am maßgeblichen Fristende"]

def Facts.expressNewTiming (f : Facts) (demand : Demand) (cutoff : Tick) : Guard :=
  f.nonSupply.timingChange.guard "Wirksame ausdrückliche Abrede über andere Zeit" [expressTimingId]
    (fun change => change.applies demand f.duty cutoff)

def Facts.followingDemand (f : Facts) (cutoff : Tick) : Guard :=
  f.nonSupply.demand.guard "Maßgebliche Aufforderung des Verbrauchers" [terminationId, demandReplacementId] (fun demand =>
    let started := demand.notice.event.atTime
    .all [demand.valid f.context f.duty cutoff, f.nonSupplyAt started,
      .any [.all [.deny (f.expressNewTiming demand cutoff),
          f.missedBy demand.lastPrompt started cutoff terminationId "Rechtlich bestimmte Unverzüglichkeitsgrenze nach Aufforderung"],
        f.nonSupply.timingChange.guard "Nach Aufforderung ausdrücklich und wirksam geänderter Zeitpunkt" [expressTimingId]
          (fun change => .all [change.applies demand f.duty cutoff,
            f.missedBy change.lastAllowed change.agreement.atTime cutoff expressTimingId "Ausdrücklich geänderte Bereitstellungszeit"])]] )

def Facts.refusalBy (f : Facts) (cutoff : Tick) : Guard :=
  f.nonSupply.refusal.guard "Verweigerung der bezeichneten Bereitstellung" [refusalId]
    (fun refusal => refusal.qualifies f.context f.duty cutoff)

def Facts.predictableBy (f : Facts) (cutoff : Tick) : Guard :=
  f.nonSupply.prediction.guard "Eindeutig vorhersehbare Nichtbereitstellung" [predictableId]
    (fun prediction => prediction.qualifies f.context f.duty cutoff)

def Facts.essentialMissBy (f : Facts) (cutoff : Tick) : Guard :=
  f.nonSupply.essential.guard "Verfehlter wesentlicher Termin oder Frist" [essentialTimeId]
    (fun timing => .all [timing.material f.duty,
      (match timing.dateOrPeriodLast.last with
        | some endAt => f.duty.dueBy f.context endAt
        | none => openFact essentialTimeId "Fälligkeit zum wesentlichen Termin oder Fristablauf"),
      f.missedBy timing.dateOrPeriodLast f.context.contract.atTime cutoff essentialTimeId "Wesentlicher Termin oder Frist"])

def Facts.demandDispensableBy (f : Facts) (cutoff : Tick) : Guard :=
  .any [f.refusalBy cutoff, f.predictableBy cutoff, f.essentialMissBy cutoff]

def Facts.terminationGroundAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.duty.scope f.context, .check "Bezugszeitpunkt liegt spätestens beim Bewertungszeitpunkt" (cutoff ≤ f.context.asOf),
    f.duty.dueBy f.context cutoff,
    .any [f.followingDemand cutoff, f.essentialMissBy cutoff,
      .all [.any [f.refusalBy cutoff, f.predictableBy cutoff], f.nonSupplyAt cutoff]],
    .any [f.nonSupplyAt cutoff, fact terminationId "Recht besteht nach späterer Bereitstellung im konkreten Fall fort"
      f.nonSupply.rightSurvivesLaterDelivery]]

def Facts.terminationRightAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.terminationGroundAt cutoff, .deny f.limitation.bar]

def Facts.terminationEffective (f : Facts) : Guard :=
  f.termination.guard "Vertragsbeendigungserklärung gegenüber dem Unternehmer" [terminationEffectsId] (fun declaration =>
    .all [declaration.notice.received f.context f.duty f.context.asOf terminationEffectsId,
      f.terminationRightAt declaration.notice.event.atTime,
      fact terminationEffectsId "Erklärung bringt den Entschluss zur Beendigung des bezeichneten Vertrags zum Ausdruck" declaration.expressesDecisionToTerminate,
      fact terminationEffectsId "Erforderliche Beteiligung im bezeichneten Fall nach entsprechendem § 351 ist gewahrt" declaration.requiredParticipantsCovered])

/-- Der historische Beendigungsgrund kann auch nach wirksamer Ausübung fortbestehend belegt sein. -/
def Facts.currentTerminationRight (f : Facts) : Guard :=
  .all [f.terminationRightAt f.context.asOf, .deny f.terminationEffective]

def Facts.packageExtension (f : Facts) : Guard :=
  let arrangement := f.context.bundle
  .all [f.currentTerminationRight, arrangement.qualifies f.context.product.id,
    fact endingPackageId "Alle verbleibenden Paketbestandteile sind bestimmt" arrangement.partsComplete,
    .all (arrangement.otherParts.map fun part => absent endingPackageId s!"Interesse an {part.id} bleibt ohne das nicht bereitgestellte Produkt bestehen"
      part.interestWithoutDigitalProduct),
    .deny (.any (arrangement.otherParts.map OtherPart.telecomGuard))]

def Facts.linkedExtension (f : Facts) : Guard :=
  match f.context.linked with
  | .linked thing => .all [f.currentTerminationRight, f.context.linked.underThisContract f.context.product.id,
      fact endingLinkedId s!"Gerade die nicht bereitgestellte digitale Leistung verhindert die gewöhnliche Verwendung der Sache {thing.id}"
        thing.ordinaryUsePreventedByThisOmission]
  | .independent => .bottom
  | .unknown => openFact endingLinkedId "Verbundene Sache und Eignung zur gewöhnlichen Verwendung"
  | .disputed => fact endingLinkedId "Zuordnung der Sache zur nicht bereitgestellten Einzelpflicht ist widersprüchlich" .disputed

def Facts.replacementDamageBaseAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.terminationGroundAt cutoff,
    fact damagesId "Unternehmer hat die bezeichnete Nichtbereitstellung zu vertreten" f.compensation.responsibleForOmission]

def Facts.lossBy (f : Facts) (kind : LossKind) (cutoff : Tick) : Guard :=
  .all [f.compensation.loss.category kind "zur bezeichneten Nichtbereitstellung" damagesId,
    f.compensation.loss.occurs cutoff,
    (match f.compensation.loss.observedAt with
      | some lossAt => f.duty.dueBy f.context lossAt
      | none => openFact damagesId "Maßgeblicher Schadenszeitpunkt und Fälligkeit"),
    fact damagesId "Schadenszeit, konkrete Pflichtverletzung und Schadensentstehung passen zeitlich zusammen"
      f.compensation.lossTimingConsistentWithNonSupply]

def Facts.replacementDamagesAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.replacementDamageBaseAt cutoff, f.lossBy .inLieu cutoff]

def Facts.alongsideDamagesAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.replacementDamageBaseAt cutoff, f.lossBy .alongside cutoff]

def Facts.delayDamagesAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.replacementDamageBaseAt cutoff, f.lossBy .delay cutoff,
    fact damagesId "Verzug nach § 286 und dessen rechtlich erhebliche Zeit für den konkreten Schaden sind separat bestimmt"
      f.compensation.defaultUnder286ForThisLoss,
    fact damagesId "Der konkrete Schaden wurde gerade durch den Verzug verursacht" f.compensation.loss.delayCausation]

def Facts.expensesAt (f : Facts) (cutoff : Tick) : Guard :=
  .all [f.replacementDamageBaseAt cutoff,
    match f.compensation.expense with
    | some expense => .all [expense.reliance, expense.purpose]
    | none => openFact expensesId "Vergebliche Aufwendung wurde der Einzelpflicht zugeordnet"]

def Facts.wholePerformanceDamagesDemanded (f : Facts) : Guard :=
  f.compensation.wholePerformanceClaim.guard "Verlangen von Schadensersatz statt der gesamten Leistung" [wholeDamagesEffectsId] (fun notice =>
    .all [notice.received f.context f.duty f.context.asOf wholeDamagesEffectsId,
      f.replacementDamagesAt notice.event.atTime,
      fact wholeDamagesEffectsId "Das Verlangen betrifft Schadensersatz statt der gesamten Leistung" f.compensation.correspondsToEntirePerformance])

private def makeBranch (subject id : String) (sources : List String) (outcome : String) (guard : Guard) : Branch String :=
  ⟨id, sources, subject, outcome, guard, none⟩

def Context.scopeRules (f : Context) : List (Branch String) :=
  let product := f.product.id
  let applies := f.generalScope
  let candidate := f.contractBasis
  let offer := fact priceId "Bewertete Leistung ist Vertragsgegenstand" f.product.objectOfPromisedSupplyByTrader
  let otherMaterials := f.linked.underThisContract product
  let grouping := f.bundle.qualifies product
  [makeBranch product "digital-content" [contentId] "Geschuldet sind in digitaler Form erstellte und digital bereitzustellende Daten" f.product.kind.digitalContent,
   makeBranch product "digital-service-data" [dataFunctionId] "Der Dienst ermöglicht mindestens eine der gesetzlichen Funktionen für digitale Daten" f.product.kind.dataFunction,
   makeBranch product "digital-service-interaction" [interactionId] "Der Dienst ermöglicht die gemeinsame Nutzung von oder Interaktion mit benannten digitalen Nutzerdaten" f.product.kind.interactionFunction,
   makeBranch product "price-scope" [priceId] "Der Untertitel erfasst die bezeichnete Bereitstellung im Preisvertrag" (.all [applies, f.price.hasPrice]),
   makeBranch product "digital-representation-is-price" [digitalValueId] "Die im Vertrag geschuldete digitale Wertdarstellung ist ein Preis im Sinne des Untertitels"
      (.all [candidate, f.price.hasPrice, .check "Rechtlich als digitale Wertdarstellung eingeordnet" (f.price == .digitallyRepresentedValue)]),
   makeBranch product "data-scope" [personalDataId] "Der Untertitel erfasst die bezeichnete Bereitstellung im personenbezogenen Datenvertrag" (.all [applies, f.personalDataBasis]),
   makeBranch product "data-basis-exception" [restrictedUseId] "Der gesetzliche Verarbeitungszweck schließt die Einbeziehung allein über den Datenkanal aus"
      (.all [candidate, f.personalDataSuppliedOrPromised, f.data.exemptUse]),
   makeBranch product "custom-product-in-scope" [bespokeId] "Die Entwicklung nach Vorgabe dieses Verbrauchers lässt den Untertitel anwendbar"
      (.all [applies, fact bespokeId "Produkt wurde oder wird nach Spezifikationen des Verbrauchers entwickelt" f.product.developedToConsumersSpecifications]),
   makeBranch product "physical-carrier-in-scope" [carrierId] "Der Untertitel erfasst den körperlichen Träger, der ausschließlich dem digitalen Inhalt dient"
      (.all [applies, f.carrier]),
   makeBranch product "physical-carrier-excludes-b-and-c" [carrierDeliveryId] "Für die Bereitstellung des ausschließlich körperlichen Inhaltsträgers gelten §§ 327b und 327c im Untertitel nicht"
      (.all [applies, f.carrier]),
   makeBranch product "telecom-number-independent" [interpersonalId] "Der nummernunabhängige interpersonelle Dienst fällt nicht unter die Telekommunikationsausnahme"
      (.all [candidate, offer, f.exceptions.telecommunications.isNumberIndependent]),
   makeBranch product "package-contract" [packageId] "Ein Paketvertrag über digitale und weitere Leistungen zwischen denselben Parteien ist belegt"
      (.all [candidate, offer, f.product.kind.digital, grouping]),
   makeBranch product "package-digital-portion" [packagePortionId] "Die digitale Komponente des Pakets unterliegt dem Untertitel. Für die anderen Komponenten gelten gesonderte Rechtsfolgen"
      (.all [applies, grouping]),
   makeBranch product "thing-with-digital-product" [linkedId] "Vertrag über die Sache mit enthaltenem oder verbundenem Digitalprodukt fällt für diesen Produktbestandteil in den Untertitel"
      (.all [applies, otherMaterials, .deny (f.linked.essentialGoods product)]),
   makeBranch product "linked-digital-portion" [linkedPortionId] "Die Anwendung auf eine Sache nach § 327a Absatz 2 ist auf den digitalen Bestandteil bezogen"
      (.all [applies, otherMaterials, .deny (f.linked.essentialGoods product)]),
   makeBranch product "sale-with-essential-digital-elements" [essentialGoodsId] "Der Kauf einer Ware mit für ihre Funktion notwendig verknüpftem Digitalprodukt fällt für diesen Bestandteil nicht unter § 327a Absatz 2"
      (.all [candidate, f.product.kind.digital, f.linked.essentialGoods product, .deny f.carrier]),
   makeBranch product "seller-obligation-in-doubt" [sellerDutyId] "Im Zweifel ist die digitale Bereitstellung in der Verkäuferpflicht der Ware mit digitalen Elementen eingeschlossen"
      f.sellerDutyInDoubt] ++
  (f.exclusionCandidates.map fun (id, condition) =>
    makeBranch product ("sector-exception-" ++ id) [id] "Die bezeichnete Bereichsausnahme sperrt den untersuchten digitalen Untertitel für den Leistungsgegenstand"
      (.all [candidate, offer, condition]))

def Facts.provisionRules (f : Facts) : List (Branch String) :=
  let scope := f.duty.scope f.context
  let now := f.context.asOf
  let subject := f.duty.ref.item
  [makeBranch subject "digital-provision-duty" [dutyId] "Die gesetzlichen Bereitstellungsweisen und Zeitregeln erfassen die konkret geschuldete Bereitstellung" scope,
   makeBranch subject "may-request-prompt-provision" [timelyDemandId] "Der Verbraucher kann ohne vereinbarten Zeitpunkt ab Vertragsschluss unverzügliche Bereitstellung verlangen"
      (.all [scope, f.duty.timing.agreementMissing]),
   makeBranch subject "trader-may-provide-immediately" [immediateProvisionId] "Der Unternehmer darf ohne vereinbarten Zeitpunkt die konkrete Bereitstellung sofort bewirken"
      (.all [scope, f.duty.timing.agreementMissing]),
   makeBranch subject "content-provided" [contentProvisionId] "Digitaler Inhalt oder geeignete Mittel für seinen Zugang oder Download sind für die bezeichnete Bereitstellung überlassen oder zugänglich"
      (.all [scope, f.context.product.kind.digitalContent,
        f.delivery.knownBy f.context now fun event => event.contentGuard f.context f.duty now]),
   makeBranch subject "service-provided" [serviceProvisionId] "Die bezeichnete digitale Dienstleistung selbst wurde dem Verbraucher zugänglich gemacht"
      (.all [scope, f.context.product.kind.digitalService,
        f.delivery.knownBy f.context now fun event => event.serviceGuard f.context f.duty now]),
   makeBranch subject "individual-provision-in-series" [seriesId] "Die Zeit- und Bereitstellungsregeln gelten für diesen einzelnen Bestandteil der geschuldeten Reihe"
      (.all [scope, .check "Bereitstellung ist als Teil einer vertraglichen Reihe bezeichnet" f.duty.ref.series.isSome]),
   makeBranch subject "burden-of-proof-on-trader" [proofBurdenId] "Der Unternehmer trägt die Beweislast für die rechtliche Bereitstellung nach § 327b Absätze 1 bis 4"
      scope,
   makeBranch subject "partial-provision-defect-interface" [terminationId, contentProvisionId, serviceProvisionId]
      "Quantitative Teilleistung dieses Bereitstellungsvorgangs gehört zur Mangelprüfung nach §§ 327d ff."
      (.all [scope, f.delivery.knownBy f.context now fun event => .all [event.provision f.context f.duty now, event.quantity.partial]])]

def Facts.remedyRules (f : Facts) : List (Branch String) :=
  let now := f.context.asOf
  let subject := f.duty.ref.item
  let scope := f.duty.scope f.context
  let right := f.currentTerminationRight
  let effective := f.terminationEffective
  let effectiveAt := if effective.established then f.termination.selected.map (·.notice.event.atTime) else none
  let absence := f.demandDispensableBy now
  let damages := f.replacementDamagesAt now
  let delayDamage := f.delayDamagesAt now
  let alongsideDamage := f.alongsideDamagesAt now
  [makeBranch subject "termination-ground-for-nonsupply" [terminationId] "Fehlende oder verspätete Bereitstellung trägt den sachlichen Beendigungsgrund im untersuchten Zeitrahmen"
      (f.terminationGroundAt now),
   makeBranch subject "consumer-can-terminate-digital-component" [terminationId, limitationId] "Der Verbraucher kann den betroffenen digitalen Vertragsumfang wegen Nichtbereitstellung beenden"
      right,
   makeBranch subject "explicit-revised-timing" [expressTimingId] "Nach dieser Aufforderung wird eine andere Bereitstellungszeit durch wirksame ausdrückliche Vereinbarung bestimmt"
      (.all [scope, f.nonSupply.demand.guard "Wirksame Aufforderung des Verbrauchers" [terminationId]
        (fun demand => .all [demand.valid f.context f.duty now, f.nonSupplyAt demand.notice.event.atTime, f.expressNewTiming demand now])]),
   makeBranch subject "replacement-damages" [damagesId] "Die bewerteten Voraussetzungen des Schadensersatzes statt der Leistung nach §§ 280 und 281 für diese Nichtbereitstellung sind erfüllt"
      damages,
   makeBranch subject "delay-damages" [damagesId] "Der konkreten Nichtbereitstellung zugeordneter Verzögerungsschadensersatz nach §§ 280 und 286 ist gestützt"
      delayDamage,
   makeBranch subject "damages-alongside-performance" [damagesId] "Anderer Schadensersatz neben der Leistung wegen der bezeichneten Pflichtverletzung nach § 280 Absatz 1 ist gestützt"
      alongsideDamage,
   makeBranch subject "expenses-instead-of-replacement-damages" [expensesId] "Billige, im Vertrauen auf die Leistung getätigte vergebliche Aufwendungen sind als Ersatzalternative gestützt"
      (f.expensesAt now),
   makeBranch subject "demand-replaces-cure-period" [demandReplacementId] "Beim bezeichneten § 281-Weg greift die zusätzliche Aufforderung anstelle der angemessenen Fristsetzung"
      (.all [scope, f.followingDemand now]),
   makeBranch subject "impossibility-claims-unaffected" [impossibilityId]
      "Die eigenständigen Anspruchswege für Unmöglichkeit nach § 283 oder § 311a Absatz 2 bleiben unberührt. Ihre Voraussetzungen sind gesondert zu prüfen"
      scope,
   makeBranch subject "demand-dispensable-for-refusal" [refusalId] "Die Aufforderung ist aufgrund der auf diese Bereitstellung bezogenen Verweigerung entbehrlich"
      (.all [scope, f.refusalBy now]),
   makeBranch subject "demand-dispensable-for-apparent-nonsupply" [predictableId] "Die Aufforderung ist aufgrund eindeutig erkennbarer Nichtbereitstellung entbehrlich"
      (.all [scope, f.predictableBy now]),
   makeBranch subject "demand-dispensable-for-essential-timing" [essentialTimeId] "Die Aufforderung ist aufgrund des verfehlten wesentlichen Termins oder Fristablaufs entbehrlich"
      (.all [scope, f.essentialMissBy now]),
   makeBranch subject "default-reminder-dispensable" [noReminderId, refusalId, predictableId, essentialTimeId]
      "Die Mahnung für § 286 ist in dieser bestimmten Fallgruppe entbehrlich. Der Eintritt von Verzug hängt von dessen übrigen Voraussetzungen ab"
      (.all [scope, absence]),
   { makeBranch subject "effective-consumer-termination" [terminationEffectsId]
      "Für die wirksam zugegangene Beendigungserklärung gelten die Rechtsfolgen der §§ 327o und 327p entsprechend"
      effective with eventAt := effectiveAt },
   makeBranch subject "effects-of-whole-performance-damages-demand" [wholeDamagesEffectsId]
      "Auf das wirksame Verlangen von Schadensersatz statt der gesamten Leistung sind §§ 327o und 327p entsprechend anzuwenden"
      f.wholePerformanceDamagesDemanded,
   makeBranch subject "damages-compatible-with-termination" [cumulativeId]
      "Die bereits begründete Beendigung und der gesondert gestützte Schadensersatz sind entsprechend § 325 vereinbar"
      (.all [effective, .any [damages, delayDamage, alongsideDamage]]),
   makeBranch subject "termination-barred-by-invoked-limitation" [limitationId]
      "Die geltend gemachte rechtlich einschlägige Verjährung sperrt im bezeichneten Fall die Beendigung entsprechend § 218"
      (.all [f.terminationGroundAt now, f.limitation.bar]),
   makeBranch f.context.contract.id "termination-extends-to-package" [endingPackageId]
      "Der Verbraucher kann sich bei fehlendem Interesse auch von allen übrigen belegten Bestandteilen des Paketvertrags lösen"
      f.packageExtension,
   makeBranch f.context.contract.id "telecom-package-exception" [telecomPackageId]
      "Enthält das Paket als anderen Bestandteil einen Telekommunikationsdienst nach § 3 Nummer 61 TKG, greift die Erweiterung nach § 327c Absatz 6 Satz 1 nicht"
      (.all [right, f.context.bundle.qualifies f.context.product.id,
        .any (f.context.bundle.otherParts.map OtherPart.telecomGuard)]),
   makeBranch f.context.contract.id "termination-extends-to-linked-contract" [endingLinkedId]
      "Der Verbraucher kann sich von allen Bestandteilen des Vertrags über die verbundene Sache lösen, wenn gerade das nicht bereitgestellte Produkt deren gewöhnliche Verwendung verhindert"
      f.linkedExtension]

def Facts.rules (f : Facts) : List (Branch String) :=
  f.context.scopeRules ++ f.provisionRules ++ f.remedyRules

def Facts.hasEffect (f : Facts) (id : String) : Bool :=
  f.rules.any fun branch => branch.id == id && branch.supported

def Facts.hasNegativeFinding (f : Facts) (id : String) : Bool :=
  f.rules.any fun branch => branch.id == id && branch.guard.established false

def Facts.hasOpenFinding (f : Facts) (id : String) : Bool :=
  f.rules.any fun branch => branch.id == id && !branch.supported && !branch.guard.established false

namespace Examples

private def noEvent : Record α := ⟨none, .yes⟩
private def recorded (value : α) : Record α := ⟨some value, .yes⟩
private def occurred (name : String) (time : Tick) : Occurrence := ⟨name, time, .yes⟩
private def endAt (time : Tick) : LastAllowed := ⟨some time, .yes⟩
private def dueAt (time : Tick) : Due := ⟨some time, .yes, .yes⟩
private def fullHistory (through : Tick) (events : List Delivery := []) : DeliveryHistory := ⟨events, some through, .yes⟩
private def modeledContract : Contract := {
  id := "Vertrag-K", customer := "Lale", business := "Studio-F", atTime := 1, concluded := .yes,
  otherwiseEffective := .yes, customerStatus := .given .yes, businessStatus := .given .yes, normApplicable := .yes }
private def ordinaryExclusions : Exclusions := {
  telecommunications := .notTelecom, treatmentUnder630a := .no, gambling := { gamblingService := .no }, financialService := .no,
  software := { provisionOfSoftware := .no }, publicEvent := { toThePublic := .no }, informationWithinReferencedIwg := .no }
private def noPersonalData : DataExchange := ⟨.no, .no, .no, .no⟩
private def activeData : DataExchange := ⟨.no, .yes, .no, .yes⟩
private def exclusiveData : DataExchange := ⟨.yes, .no, .yes, .no⟩
private def ebook : Product := {
  id := "E-Book", kind := .content ⟨.yes, .yes⟩, objectOfPromisedSupplyByTrader := .yes,
  developedToConsumersSpecifications := .no, carrier := .noPhysicalCarrier }
private def cloud : Product := { ebook with kind := .service { enablesStorage := .yes } }
private def sharedService : Product := { ebook with kind := .service {
  enablesCreation := .no, enablesProcessing := .no, enablesStorage := .no, enablesAccess := .no,
  enablesSharing := .yes, enablesOtherInteraction := .no, userUploadedOrCreatedDigitalData := .yes } }
private def deliveryUnit : UnitRef := ⟨"Vertrag-K", "E-Book", "Ausgabe-1", none⟩
private def absentNonSupply : NonSupply := {
  demand := noEvent, timingChange := noEvent, refusal := noEvent, prediction := noEvent, essential := noEvent,
  rightSurvivesLaterDelivery := .unknown }
private def standard : Facts := {
  context := {
    contract := modeledContract, asOf := 30, product := ebook, price := .monetary,
    data := noPersonalData, exceptions := ordinaryExclusions, transition := .contractFrom2022,
    bundle := ⟨.no, [], .yes⟩, linked := .independent },
  duty := { ref := deliveryUnit, specificallyOwed := .yes, timing := .agreed (dueAt 8) },
  delivery := fullHistory 30, nonSupply := absentNonSupply,
  limitation := ⟨.no, .no, .no⟩, termination := noEvent }
private def notice (name : String) (time : Tick) : ConsumerNotice :=
  ⟨occurred name time, deliveryUnit, "Lale", "Studio-F", .yes⟩
private def demandsProvision : Demand := ⟨notice "Aufforderung an Studio-F" 12, .yes, endAt 17⟩
private def demanded : Facts := { standard with nonSupply := { absentNonSupply with demand := recorded demandsProvision } }
private def showOnlyUntil (f : Facts) (now : Tick) : Facts :=
  { f with context := { f.context with asOf := now }, delivery := { f.delivery with checkedThrough := some now } }
private def noAgreedTime : Facts := { standard with duty := { standard.duty with timing := .noAgreement (dueAt 1) } }
private def withProduct (product : Product) (f : Facts := standard) : Facts := { f with context := { f.context with product } }
private def withExclusions (exception : Exclusions) (f : Facts := standard) : Facts :=
  { f with context := { f.context with exceptions := exception } }
private def digitalPrice : Facts := { standard with context := { standard.context with price := .digitallyRepresentedValue } }
private def dataOnly : Facts := { standard with context := { standard.context with price := .noPrice, data := activeData } }
private def dataUseRestricted : Facts := { dataOnly with context := { dataOnly.context with data := exclusiveData } }
private def pricedRestrictedData : Facts := { dataUseRestricted with context := { dataUseRestricted.context with price := .monetary } }
private def openIwgReference : Facts := { standard with context := { standard.context with
  exceptions := { ordinaryExclusions with informationWithinReferencedIwg := .unknown } } }
private def linkedThing : LinkedThing := {
  id := "Lesegerät", relation := .contained, contractIsSaleOfGoods := .yes, thingCanFunctionWithoutProduct := .yes,
  whichDigitalSupplySellerOwesIsInDoubt := .no, thingAlsoCoveredByThisContract := .yes, ordinaryUsePreventedByThisOmission := .yes }
private def linkedContract : Facts := { demanded with context := { demanded.context with linked := .linked linkedThing } }
private def separatelyBoughtThing : Facts := { linkedContract with context := { linkedContract.context with linked := .linked {
  linkedThing with thingCanFunctionWithoutProduct := .no, thingAlsoCoveredByThisContract := .no } } }
private def unrelatedUseProblem : Facts := { linkedContract with context := { linkedContract.context with linked := .linked {
  linkedThing with ordinaryUsePreventedByThisOmission := .no } } }
private def essentialPurchase : Facts := { linkedContract with context := { linkedContract.context with linked := .linked {
  linkedThing with thingCanFunctionWithoutProduct := .no, whichDigitalSupplySellerOwesIsInDoubt := .yes } } }
private def soleCarrier : Facts := withProduct { ebook with carrier := .carriesOnlyThisContent } essentialPurchase
private def packageParts : PackageArrangement := ⟨.yes, [⟨"Kursbegleitbuch", .thing, .no⟩], .yes⟩
private def wholeBundle : Facts := { demanded with context := { demanded.context with bundle := packageParts } }
private def telecomBundle : Facts := { wholeBundle with context := { wholeBundle.context with bundle := {
  packageParts with otherParts := [⟨"Kommunikationsdienst", .service .numberIndependentInterpersonal, .no⟩] } } }

private def byDownload : Delivery := {
  event := occurred "Link zum geschuldeten E-Book" 16, ref := deliveryUnit, attributedToTrader := .yes,
  recipient := .directlyTo "Lale", provided := .downloadTool .yes ⟨.yes, .no⟩, quantity := .complete }
private def ownLocker : Delivery := { byDownload with recipient := .facility "von Lale benannte Ablage" .yes }
private def wrongLocker : Delivery := { byDownload with recipient := .facility "unbekannte Ablage" .no }
private def actualService : Delivery := { byDownload with provided := .accessibleService .yes }
private def incompleteChapter : Delivery := { byDownload with
  event := occurred "Akzeptiertes Teilkapitel" 11, quantity := .onlyPart .no,
  provided := .content ⟨.yes, .yes⟩ }
private def secondInSeries : UnitRef := { deliveryUnit with item := "Ausgabe-2", series := some "Monatliche Ausgaben" }
private def firstInSeries : UnitRef := { secondInSeries with item := "Ausgabe-1" }
private def seriesSecond : Facts := { standard with
  duty := { standard.duty with ref := secondInSeries }, delivery := fullHistory 30 [{ byDownload with ref := firstInSeries }] }
private def seriesFirst : Facts := { seriesSecond with duty := { seriesSecond.duty with ref := firstInSeries } }
private def deliveredVia (event : Delivery) (f : Facts := demanded) : Facts := { f with delivery := fullHistory 30 [event] }
private def deliveryUnknown : Facts := { demanded with delivery := { checkedThrough := some 30, scopeComplete := .no } }
private def deliveryLate : Facts := deliveredVia { byDownload with event := occurred "Verspätet bereitgestellt" 22 }
private def newTiming : NewTiming := ⟨occurred "Neuer Liefertermin, beide Parteien" 15, deliveryUnit, .yes, .yes, .yes, endAt 34⟩
private def postponed : Facts := { demanded with nonSupply := { demanded.nonSupply with timingChange := recorded newTiming } }
private def purportedPostponement : Facts := { postponed with nonSupply := { postponed.nonSupply with
  timingChange := recorded { newTiming with agreedExpressly := .no } } }
private def refusedAt (time : Tick) : Facts := { standard with nonSupply := { absentNonSupply with
  refusal := recorded ⟨occurred "Verweigerung durch Studio-F" time, deliveryUnit, .yes⟩ } }
private def apparent : Facts := { standard with nonSupply := { absentNonSupply with
  prediction := recorded ⟨occurred "Eindeutiger Umstand zur Nichterfüllung" 9, deliveryUnit, .yes⟩ } }
private def essentialTime : Facts := { standard with nonSupply := { absentNonSupply with
  essential := recorded ⟨deliveryUnit, endAt 8, .no, .yes⟩ } }
private def wrongTime : Facts := { standard with nonSupply := { absentNonSupply with
  essential := recorded ⟨deliveryUnit, endAt 7, .yes, .no⟩ } }
private def endedAt (time : Tick) : Facts := { demanded with termination := recorded ⟨notice "Beendigung durch Lale" time, .yes, .yes⟩ }
private def eligibleCompensation : Compensation := {
  responsibleForOmission := .yes,
  loss := { kind := .inLieu, observedAt := some 23, harm := .yes, causedByBreach := .yes },
  lossTimingConsistentWithNonSupply := .yes,
  expense := some ⟨"Unbrauchbar gewordene Vorbereitung", .yes, .yes, .yes, .yes⟩,
  wholePerformanceClaim := recorded (notice "Verlangen statt der ganzen Leistung" 24),
  correspondsToEntirePerformance := .yes }
private def lossAndEnded : Facts := { endedAt 25 with compensation := eligibleCompensation }
private def lossAndNoDefault : Facts := { refusedAt 8 with compensation := { eligibleCompensation with
  defaultUnder286ForThisLoss := .no, loss := { eligibleCompensation.loss with kind := .delay, delayCausation := .yes } } }
private def lossAndDefault : Facts := { lossAndNoDefault with compensation := { lossAndNoDefault.compensation with defaultUnder286ForThisLoss := .yes } }
private def barred : Facts := { lossAndEnded with limitation := ⟨.yes, .no, .yes⟩ }
private def obligationNotEnforceable : Facts := { demanded with
  duty := { demanded.duty with timing := .agreed { (dueAt 8) with enforceable := .no } } }
private def genericExpenseCase : Facts := { demanded with compensation := { eligibleCompensation with loss := { kind := .unknown, harm := .no } } }

private def showCase (id description : String) (f : Facts) (issues : List String := []) : PackageCase :=
  ⟨"DIGI-" ++ id, description, f.rules, some f.context.asOf, [], issues⟩

def cases : List PackageCase := [
  showCase "DIGITAL-PRICE" "Der Verbraucher schuldet nach rechtlicher Einordnung eine digitale Wertdarstellung für das angegebene E-Book." digitalPrice,
  showCase "DATA-PROMISE" "Der Verbraucher schuldet keinen Preis und hat dem Unternehmer personenbezogene Daten für einen weiteren Verarbeitungszweck versprochen." dataOnly,
  showCase "DATA-EXCLUSIVE-PURPOSE" "Die ohne Preis überlassenen personenbezogenen Daten werden ausschließlich für Vertragsleistung oder rechtliche Anforderungen verarbeitet." dataUseRestricted,
  showCase "PRICE-INDEPENDENT-OF-DATA" "Dieselben ausschließlich zur Vertragsleistung verarbeiteten Daten werden neben einem selbständig vereinbarten Geldpreis überlassen." pricedRestrictedData,
  showCase "CUSTOM-SOFTWARE" "Die beschriebene digitale Anwendung mit Datenspeicherung wird für diesen Verbraucher nach seiner Spezifikation entwickelt."
    (withProduct { cloud with developedToConsumersSpecifications := .yes }),
  showCase "SHARED-DATABASE" "Die digitale Dienstleistung ermöglicht nur die gemeinsame Nutzung von Nutzern digital hochgeladener Daten." (withProduct sharedService),
  showCase "SHARING-WITHOUT-USER-DATA" "Die gemeinsame Nutzung ist möglich, aber die Daten sind weder vom Verbraucher noch von anderen Nutzern hochgeladen oder erstellt."
    (withProduct { sharedService with kind := .service {
      enablesCreation := .no, enablesProcessing := .no, enablesStorage := .no,
      enablesAccess := .no, enablesSharing := .yes, userUploadedOrCreatedDigitalData := .no } }),
  showCase "SOLE-PHYSICAL-CARRIER" "Der Datenträger trägt ausschließlich dieses E-Book. Geprüft wird die Abgrenzung des Untertitels von §§ 327b–327c und vom Verkäuferzweifel." soleCarrier,
  showCase "NON-DIGITAL-ONLINE" "Der Unternehmer schuldet persönliche Fachberatung und sendet ihr Ergebnis per E-Mail." (withProduct { ebook with kind := .ordinaryService .yes }),
  showCase "TELECOM" "Der bezeichnete digitale Netzdienst unterfällt Nummer 61 TKG. Die Nummernunabhängigkeit ist ausdrücklich ausgeschlossen."
    (withExclusions { ordinaryExclusions with telecommunications := .otherTelecom } (withProduct cloud)),
  showCase "NUMBER-INDEPENDENT" "Der für einen Preis angebotene interpersonelle Onlinedienst ist rechtlich nummernunabhängig."
    (withExclusions { ordinaryExclusions with telecommunications := .numberIndependentInterpersonal } (withProduct sharedService)),
  showCase "TREATMENT" "Diese Bereitstellung ist Teil der bezeichneten Leistung aus einem bestehenden Behandlungsvertrag nach § 630a."
    (withExclusions { ordinaryExclusions with treatmentUnder630a := .yes } (withProduct cloud)),
  showCase "GAMBLING" "Ein Glücksspiel auf individuellen elektronischen Abruf verlangt einen geldwerten Einsatz."
    (withExclusions { ordinaryExclusions with gambling := ⟨.yes, .yes, .yes⟩ } (withProduct cloud)),
  showCase "SIMULATED-GAMBLING-NO-STAKE" "Ein über einen digitalen Datendienst simuliertes Glücksspiel verlangt ausdrücklich keinen geldwerten Einsatz."
    (withExclusions { ordinaryExclusions with gambling := ⟨.yes, .no, .yes⟩ } (withProduct cloud)),
  showCase "FINANCIAL" "Die digitale Leistung ist rechtlich als Finanzdienstleistung des Unternehmers eingeordnet."
    (withExclusions { ordinaryExclusions with financialService := .yes } (withProduct cloud)),
  showCase "OPEN-SOURCE-IMPROVEMENT" "Für frei lizenzierte quelloffene Software zahlt der Verbraucher keinen Preis. Personenbezogene Daten sind allein zur Sicherheitsverbesserung dieser angebotenen Software vorgesehen."
    (withExclusions { ordinaryExclusions with software := ⟨.yes, .yes, .solelyToImproveOfferedSoftware⟩ } (withProduct cloud dataOnly)),
  showCase "OPEN-SOURCE-ADVERTISING" "Für die sonst gleiche frei und quelloffen angebotene Software werden personenbezogene Daten auch zu Werbezwecken verarbeitet."
    (withExclusions { ordinaryExclusions with software := ⟨.yes, .yes, .atLeastOneOtherPurpose⟩ } (withProduct cloud dataOnly)),
  showCase "PUBLIC-PROJECTION" "Der digitale Inhalt wird bei einer öffentlichen Darbietung durch örtliche Projektion ohne Signalübermittlung zugänglich."
    (withExclusions { ordinaryExclusions with publicEvent := ⟨.yes, .no, .yes⟩ }),
  showCase "PUBLIC-LIVESTREAM" "Die öffentliche Darbietung des digitalen Inhalts wird als Signal übertragen."
    (withExclusions { ordinaryExclusions with publicEvent := ⟨.yes, .yes, .yes⟩ }),
  showCase "IWG-REFERENCE-OPEN" "Der verbleibende Ausnahmebefund zur ausdrücklich alten IWG-Verweisung steht aus." openIwgReference
    ["Die Fallakte enthält keine Entscheidung zur Reichweite der IWG-Verweisung. Eine anderweitige öffentliche Datenzugänglichkeit ersetzt diesen Befund nicht."],
  showCase "IWG-REFERENCE-GIVEN" "Für die Prüfung wird die rechtliche Einordnung der angebotenen Information nach der ausdrücklich genannten IWG-Verweisung vorausgesetzt."
    (withExclusions { ordinaryExclusions with informationWithinReferencedIwg := .yes })
    ["Die Fallprämisse bewertet die Verweisung. Eine eigenständige Prüfung des IWG oder des DNG ist hier nicht enthalten."],
  showCase "BUNDLE" "Ein Vertrag über E-Book und Begleitbuch besteht zwischen identischen Parteien. Nach unterbliebener Bereitstellung besteht am Begleitbuch kein Interesse." wholeBundle,
  showCase "BUNDLE-TELECOM" "Neben dem E-Book enthält das Paket einen nummernunabhängigen Dienst nach § 3 Nummer 61 TKG. Das Interesse am anderen Dienst fehlt." telecomBundle,
  showCase "LINKED-NONESSENTIAL" "Das Lesegerät erfüllt seine Basisfunktionen ohne das digitale Produkt, eignet sich ohne das geschuldete Produkt konkret aber nicht zur gewöhnlichen Verwendung." linkedContract,
  showCase "LINKED-SEPARATE-CONTRACT" "Das nicht bereitgestellte digitale Produkt ist mit einem Lesegerät verbunden, das die Verbraucherin aus einem getrennten Vertrag erworben hat." separatelyBoughtThing,
  showCase "LINKED-UNRELATED-USE-PROBLEM" "Die gewöhnliche Verwendung des Lesegeräts ist wegen eines unabhängigen Defekts unmöglich. Die Nichtbereitstellung ist dafür nicht ursächlich." unrelatedUseProblem,
  showCase "ESSENTIAL-GOODS" "Eine gekaufte Ware kann ohne das konkret bezeichnete digitale Produkt ihre Funktionen nicht erfüllen. Der Umfang der Verkäuferpflicht ist im Zweifel offen." essentialPurchase,
  showCase "TRANSITION-OLDER-PROVISION-FROM-2022" "Der Vertrag entstand vor Januar 2022. Die vertragsgegenständliche Bereitstellung erfolgt ab dem Stichtag, der geprüfte Normenstand ist gesondert abgeglichen."
    { standard with context := { standard.context with transition := .earlierContract .yes } },
  showCase "TRANSITION-OLDER-CLOSED" "Der Vertrag entstand vor Januar 2022. Auch die vertragsgegenständliche Bereitstellung fällt vor den gesetzlichen Stichtag."
    { standard with context := { standard.context with transition := .earlierContract .no } },
  showCase "PROVISION-TIME-AGREED" "Für das einzelne E-Book wurde eine Bereitstellungszeit vereinbart." standard,
  showCase "PROVISION-TIME-UNAGREED" "Für die Bereitstellung wurde kein Zeitpunkt vereinbart. Fälligkeit im konkreten Fall ist als rechtlicher Zeitpunkt vorausgesetzt." noAgreedTime,
  showCase "DIRECT-DOWNLOAD" "Der Unternehmer überlässt der Verbraucherin bei t=16 geeignete Downloadmittel für genau dieses E-Book." (deliveredVia byDownload),
  showCase "DESIGNATED-FACILITY" "Die geeigneten Mittel werden in einer zuvor vom Verbraucher zur Bereitstellung benannten Einrichtung zugänglich." (deliveredVia ownLocker),
  showCase "WRONG-FACILITY" "Anstelle der benannten Einrichtung hat der Unternehmer nur eine andere Ablage für den Link benutzt." (deliveredVia wrongLocker),
  showCase "SERVICE-ACCESS" "Der Unternehmer schaltet den rechtlich geschuldeten Speicherdienst für den Verbraucher erreichbar frei." (deliveredVia actualService (withProduct cloud)),
  showCase "SERVICE-NOT-ACCESSIBLE" "Beim geschuldeten digitalen Speicherdienst verteilt der Unternehmer nur einen für Inhalte geeigneten Downloadlink." (deliveredVia byDownload (withProduct cloud)),
  showCase "SERIES-FIRST" "Die erste geschuldete Ausgabe einer Reihe wird bereitgestellt." seriesFirst,
  showCase "SERIES-SECOND" "Der bestätigte Download gehört zur ersten Ausgabe. Bewertet wird die zweite separat geschuldete Ausgabe." seriesSecond,
  showCase "TOTAL-OMISSION-UNCERTAIN" "Die Bereitstellung bleibt nach Aufforderung ungeklärt, weil die Ermittlungen ausdrücklich unvollständig sind." deliveryUnknown,
  showCase "PARTIAL-QUANTITY" "Das Produkt ist vor der Aufforderung quantitativ nur zum Teil bereitgestellt. Aus der Fallakte ergibt sich keine wirksame Zurückweisung." (deliveredVia incompleteChapter),
  showCase "PROMPT-BOUNDARY-RUNNING" "Bei t=17 ist die rechtliche Unverzüglichkeitsgrenze nach Zugang der Aufforderung noch nicht abgelaufen." (showOnlyUntil demanded 17),
  showCase "PROMPT-BOUNDARY-MISSED" "Aufforderung t=12, rechtlich bestimmte letzte unverzügliche Bereitstellung t=17, vollständiger Negativbefund bis t=30." demanded,
  showCase "EXPRESS-NEW-TIME" "Bei t=15 vereinbaren die Vertragsparteien ausdrücklich und wirksam einen späteren Bereitstellungszeitpunkt t=34." postponed,
  showCase "IMPLICIT-NEW-TIME" "Bei t=15 ist zur Änderung der Zeit keine ausdrückliche Vereinbarung getroffen worden." purportedPostponement,
  showCase "LATE-AFTER-MISSED-TIME" "Leistung wird bei t=22 nach ungenutztem Ablauf bei t=17 erbracht. Die rechtliche Fortwirkung des Rechts nach späterer Leistung ist offen." deliveryLate,
  showCase "REFUSAL" "Nach Fälligkeit ist die Verweigerung der bezeichneten Bereitstellung ohne Aufforderung festgestellt." (refusedAt 9),
  showCase "REFUSAL-BEFORE-DUE" "Der Unternehmer verweigert bereits vor Fälligkeit. Bewertet wird bei t=7 vor der rechtlichen Fälligkeit t=8." (showOnlyUntil (refusedAt 5) 7)
    ["Das Modell prüft die Beendigungsvoraussetzungen der fälligen durchsetzbaren Einzelpflicht. Eine darüber hinausgehende unmittelbare Beendigung vor Fälligkeit ist offen."],
  showCase "APPARENT-NONSUPPLY" "Es ist aus den erhobenen Umständen eindeutig feststellbar, dass diese digitale Bereitstellung ausbleiben wird." apparent,
  showCase "ESSENTIAL-DATE" "Verfehlter Termin war für den Verbraucher wesentlich. Das war für den Unternehmer aus eindeutig erkennbaren Begleitumständen ersichtlich." essentialTime,
  showCase "DATE-CANNOT-PRECEDE-DUE" "Der frei genannte Termin der Fallakte liegt vor dem rechtlich festgestellten Fälligkeitsbeginn der Bereitstellung." wrongTime,
  showCase "PREMATURE-TERMINATION" "Die Beendigungserklärung geht bei t=12 gleichzeitig mit der Aufforderung und vor Ablauf der rechtlich bestimmten Reaktionszeit zu." (endedAt 12),
  showCase "EFFECTIVE-TERMINATION" "Dem Unternehmer geht eine gesonderte Beendigungserklärung erst bei t=25 nach erfolglosem Ablauf zu." (endedAt 25),
  showCase "DAMAGES-AND-TERMINATION" "Nach ungenutztem Fristende werden ein zu vertretender Schaden statt der Leistung, ein darauf bezogenes Ganzleistungsverlangen und die spätere Beendigung geprüft." lossAndEnded,
  showCase "EXPENSE-WITHOUT-PROVED-DAMAGE" "Billige, zweckbezogene Aufwendungen wurden im Vertrauen auf die Bereitstellung getätigt, ein tatsächlicher Schaden steht ausdrücklich nicht fest." genericExpenseCase,
  showCase "NO-DEFAULT-WITHOUT-OTHER-REQUIREMENTS" "Wegen Verweigerung ist die Mahnung entbehrlich. Der Verzug für den konkreten Schaden ist ausdrücklich nicht eingetreten." lossAndNoDefault,
  showCase "DELAY-WITH-PROVED-DEFAULT" "Für den konkreten Verzögerungsschaden ist zusätzlich der Verzug nach § 286 und seine Kausalität festgestellt." lossAndDefault,
  showCase "IMPOSSIBILITY-INTERFACE" "Eine durchsetzbare Bereitstellungspflicht ist wegen des Leistungshindernisses ausgeschlossen. Die besonderen Unmöglichkeitsansprüche bleiben separat prüfbar." obligationNotEnforceable,
  showCase "LIMITATION-INVOKED" "Der Unternehmer beruft sich auf die für genau diese Pflicht rechtlich festgestellte Verjährung. Ein Schadensersatzanspruch wird getrennt geprüft." barred
]


theorem price_data_channels_distinct :
    digitalPrice.hasEffect "digital-representation-is-price" = true ∧
    dataOnly.hasEffect "data-scope" = true ∧
    dataUseRestricted.hasEffect "data-basis-exception" = true ∧
    dataUseRestricted.hasNegativeFinding "digital-provision-duty" = true ∧
    pricedRestrictedData.hasEffect "digital-provision-duty" = true := by decide

theorem statutory_categories_and_bespoke :
    standard.hasEffect "digital-content" = true ∧
    (withProduct { cloud with developedToConsumersSpecifications := .yes }).hasEffect "custom-product-in-scope" = true ∧
    (withProduct cloud).hasEffect "digital-service-data" = true ∧
    (withProduct sharedService).hasEffect "digital-service-interaction" = true ∧
    (withProduct { ebook with kind := .ordinaryService .yes }).hasNegativeFinding "digital-provision-duty" = true := by decide

theorem exclusive_carrier_uses_subtitle_but_not_digital_provision :
    soleCarrier.hasEffect "physical-carrier-in-scope" = true ∧
    soleCarrier.hasEffect "physical-carrier-excludes-b-and-c" = true ∧
    soleCarrier.hasNegativeFinding "digital-provision-duty" = true ∧
    soleCarrier.hasNegativeFinding "seller-obligation-in-doubt" = true := by decide

theorem telecom_exception_respects_the_particular_context :
    (withExclusions { ordinaryExclusions with telecommunications := .otherTelecom }
      (withProduct cloud)).hasNegativeFinding "digital-provision-duty" = true ∧
    (withExclusions { ordinaryExclusions with telecommunications := .numberIndependentInterpersonal }
      (withProduct sharedService)).hasEffect "digital-provision-duty" = true ∧
    telecomBundle.hasEffect "consumer-can-terminate-digital-component" = true ∧
    telecomBundle.hasEffect "telecom-package-exception" = true ∧
    telecomBundle.hasNegativeFinding "termination-extends-to-package" = true := by decide

theorem sector_exclusions_require_their_own_classification :
    (withExclusions { ordinaryExclusions with treatmentUnder630a := .yes }
      (withProduct cloud)).hasNegativeFinding "digital-provision-duty" = true ∧
    (withExclusions { ordinaryExclusions with financialService := .yes }
      (withProduct cloud)).hasNegativeFinding "digital-provision-duty" = true ∧
    (withExclusions { ordinaryExclusions with gambling := ⟨.yes, .yes, .yes⟩ }
      (withProduct cloud)).hasNegativeFinding "digital-provision-duty" = true ∧
    (withExclusions { ordinaryExclusions with gambling := ⟨.yes, .no, .yes⟩ }
      (withProduct cloud)).hasEffect "digital-provision-duty" = true := by decide

theorem software_and_public_events_are_limited_exceptions :
    (withExclusions { ordinaryExclusions with software := ⟨.yes, .yes, .solelyToImproveOfferedSoftware⟩ }
      (withProduct cloud dataOnly)).hasNegativeFinding "digital-provision-duty" = true ∧
    (withExclusions { ordinaryExclusions with software := ⟨.yes, .yes, .atLeastOneOtherPurpose⟩ }
      (withProduct cloud dataOnly)).hasEffect "digital-provision-duty" = true ∧
    (withExclusions { ordinaryExclusions with publicEvent := ⟨.yes, .no, .yes⟩ }).hasNegativeFinding "digital-provision-duty" = true ∧
    (withExclusions { ordinaryExclusions with publicEvent := ⟨.yes, .yes, .yes⟩ }).hasEffect "digital-provision-duty" = true := by decide

theorem iwg_requires_a_legal_classification :
    openIwgReference.hasOpenFinding "digital-provision-duty" = true ∧
    (withExclusions { ordinaryExclusions with informationWithinReferencedIwg := .yes }).hasNegativeFinding "digital-provision-duty" = true := by decide

theorem package_and_linked_extensions_stay_separate :
    wholeBundle.hasEffect "package-digital-portion" = true ∧
    wholeBundle.hasEffect "termination-extends-to-package" = true ∧
    wholeBundle.hasNegativeFinding "termination-extends-to-linked-contract" = true ∧
    linkedContract.hasEffect "linked-digital-portion" = true ∧
    linkedContract.hasEffect "termination-extends-to-linked-contract" = true ∧
    separatelyBoughtThing.hasEffect "consumer-can-terminate-digital-component" = true ∧
    separatelyBoughtThing.hasNegativeFinding "termination-extends-to-linked-contract" = true ∧
    separatelyBoughtThing.hasNegativeFinding "thing-with-digital-product" = true ∧
    separatelyBoughtThing.hasNegativeFinding "sale-with-essential-digital-elements" = true ∧
    unrelatedUseProblem.hasNegativeFinding "termination-extends-to-linked-contract" = true ∧
    essentialPurchase.hasNegativeFinding "digital-provision-duty" = true ∧
    essentialPurchase.hasEffect "seller-obligation-in-doubt" = true := by decide

theorem transition_gates_scope :
    ({ standard with context := { standard.context with transition := .earlierContract .yes } } : Facts).hasEffect
      "digital-provision-duty" = true ∧
    ({ standard with context := { standard.context with transition := .earlierContract .no } } : Facts).hasNegativeFinding
      "digital-provision-duty" = true := by decide

theorem agreed_time_takes_precedence :
    noAgreedTime.hasEffect "may-request-prompt-provision" = true ∧
    noAgreedTime.hasEffect "trader-may-provide-immediately" = true ∧
    standard.hasNegativeFinding "may-request-prompt-provision" = true := by decide

theorem access_methods_and_their_recipients :
    (deliveredVia byDownload).hasEffect "content-provided" = true ∧
    (deliveredVia ownLocker).hasEffect "content-provided" = true ∧
    (deliveredVia wrongLocker).hasNegativeFinding "content-provided" = true ∧
    (deliveredVia actualService (withProduct cloud)).hasEffect "service-provided" = true ∧
    (deliveredVia byDownload (withProduct cloud)).hasNegativeFinding "service-provided" = true := by decide

theorem series_requires_the_correct_instance :
    seriesFirst.hasEffect "individual-provision-in-series" = true ∧
    seriesFirst.hasEffect "content-provided" = true ∧
    seriesSecond.hasNegativeFinding "content-provided" = true := by decide

theorem burden_and_partial_performance_do_not_decide_omission :
    deliveryUnknown.hasEffect "burden-of-proof-on-trader" = true ∧
    deliveryUnknown.hasOpenFinding "termination-ground-for-nonsupply" = true ∧
    (deliveredVia incompleteChapter).hasEffect "partial-provision-defect-interface" = true ∧
    (deliveredVia incompleteChapter).hasNegativeFinding "termination-ground-for-nonsupply" = true := by decide

theorem demand_boundary_and_express_reagreement :
    (showOnlyUntil demanded 17).hasNegativeFinding "consumer-can-terminate-digital-component" = true ∧
    demanded.hasEffect "consumer-can-terminate-digital-component" = true ∧
    demanded.hasEffect "demand-replaces-cure-period" = true ∧
    postponed.hasEffect "explicit-revised-timing" = true ∧
    postponed.hasNegativeFinding "consumer-can-terminate-digital-component" = true ∧
    purportedPostponement.hasEffect "consumer-can-terminate-digital-component" = true ∧
    deliveryLate.hasOpenFinding "consumer-can-terminate-digital-component" = true := by decide

theorem demand_and_default_exceptions_do_not_create_default :
    lossAndNoDefault.hasEffect "demand-dispensable-for-refusal" = true ∧
    apparent.hasEffect "demand-dispensable-for-apparent-nonsupply" = true ∧
    essentialTime.hasEffect "demand-dispensable-for-essential-timing" = true ∧
    wrongTime.hasNegativeFinding "demand-dispensable-for-essential-timing" = true ∧
    lossAndNoDefault.hasEffect "default-reminder-dispensable" = true ∧
    lossAndNoDefault.hasNegativeFinding "delay-damages" = true ∧
    lossAndDefault.hasEffect "delay-damages" = true := by decide

theorem termination_requires_maturity_and_valid_exercise :
    (endedAt 12).hasNegativeFinding "effective-consumer-termination" = true ∧
    (endedAt 25).hasEffect "effective-consumer-termination" = true ∧
    (endedAt 25).hasEffect "termination-ground-for-nonsupply" = true ∧
    (endedAt 25).hasNegativeFinding "consumer-can-terminate-digital-component" = true ∧
    (((endedAt 25).rules.find? (·.id == "effective-consumer-termination")).bind (·.eventAt)) = some 25 ∧
    barred.hasEffect "termination-barred-by-invoked-limitation" = true ∧
    barred.hasNegativeFinding "effective-consumer-termination" = true ∧
    barred.hasEffect "replacement-damages" = true := by decide

theorem remedies_are_separately_supported :
    lossAndEnded.hasEffect "effective-consumer-termination" = true ∧
    lossAndEnded.hasEffect "replacement-damages" = true ∧
    lossAndEnded.hasEffect "effects-of-whole-performance-damages-demand" = true ∧
    lossAndEnded.hasEffect "damages-compatible-with-termination" = true ∧
    genericExpenseCase.hasEffect "expenses-instead-of-replacement-damages" = true ∧
    obligationNotEnforceable.hasNegativeFinding "termination-ground-for-nonsupply" = true ∧
    obligationNotEnforceable.hasEffect "impossibility-claims-unaffected" = true := by decide

end Examples

theorem exclusive_carrier_refutes_delivery_scope (f : Context) (h : f.carrier.established = true) :
    f.deliveryScope.established false = true := by
  simp [Context.deliveryScope, Guard.all, Guard.established, Guard.deny, h]

theorem mismatched_delivery_cannot_qualify (e : Delivery) (f : Context) (d : Duty) (t : Tick)
    (h : (e.ref == d.ref) = false) : (e.provision f d t).established false = true := by
  simp [Delivery.provision, Delivery.contentGuard, Delivery.serviceGuard, Delivery.by, Guard.all,
    Guard.any, Guard.established, Guard.check, h, Guard.fact]

def package : Package :=
  ⟨"digital-product-scope", "Digitale Produkte, Anwendungsbereich und Nichtbereitstellung nach §§ 327–327c BGB", Examples.cases⟩

end GermanLegalLean.BGB.DigitalProductScope
