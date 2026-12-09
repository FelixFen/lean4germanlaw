import GermanLegalLean.Statutes.BGB.ConsumerGoodsDelivery
import GermanLegalLean.Statutes.BGB.PurchasePriceReductionAndWarranties

namespace GermanLegalLean.BGB.ConsumerGuarantees

open PurchasePriceReductionAndWarranties (Guarantee GuaranteeCase DurabilityCase)
open PurchaseDefectRemediesAndLimitation (DatedOccurrence sameSale)
open PerformanceBreach (Occurrence)

abbrev understandableSource := "bgb.479.1.1.simple-understandable-guarantee-declaration"
abbrev requiredContentSource := "bgb.479.1.2.mandatory-declaration-content"
abbrev rightsSource := "bgb.479.1.2.1.statutory-rights-and-free-exercise"
abbrev issuerSource := "bgb.479.1.2.2.guarantor-name-and-address"
abbrev procedureSource := "bgb.479.1.2.3.claim-procedure"
abbrev goodsSource := "bgb.479.1.2.4.designated-goods"
abbrev termsSource := "bgb.479.1.2.5.terms-duration-and-territory"
abbrev durableSource := "bgb.479.2.1.durable-medium-by-delivery"
abbrev minimumSource := "bgb.479.3.1.minimum-cure-right-against-manufacturer"
abbrev validitySource := "bgb.479.4.1.guarantee-survives-listed-requirement-failures"

private def branch (id : String) (sources : List String) (subject outcome : String) (guard : Guard)
    (t : Option Tick := none) : Branch String :=
  ⟨"consumer-guarantees-" ++ id, sources, subject, outcome, guard, if guard.established then t else none⟩

structure GuaranteeContext where
  guarantee : Guarantee
  consumerPurchase : ConsumerGoodsDelivery.Facts
  consumerGuaranteeRulesApplyToThisComponent : Evidence := .unknown
  deriving Repr

def GuaranteeContext.subject (f : GuaranteeContext) : String :=
  f.consumerPurchase.sale.subject ++ s!", Garantie {f.guarantee.id} des Garantiegebers {f.guarantee.issuer}"

def GuaranteeContext.scope (f : GuaranteeContext) (src : String) : Guard := .all [
  f.guarantee.scope src, f.consumerPurchase.supplementary,
  .check "Garantie und Verbrauchsgüterkauf gehören zu genau demselben Kaufgegenstand und Käufer"
    (sameSale f.guarantee.statutory.sale f.consumerPurchase.sale),
  .fact "§ 479 ist für diese konkrete Garantie und diesen Kaufbestandteil rechtlich einschlägig"
    f.consumerGuaranteeRulesApplyToThisComponent [src]]

structure DeclarationLink where
  guarantee : String
  purchase : String
  item : String
  issuer : String
  buyer : String
  deriving BEq, Repr

def DeclarationLink.from (f : GuaranteeContext) : DeclarationLink :=
  ⟨f.guarantee.id, f.consumerPurchase.sale.id, f.consumerPurchase.sale.thing, f.guarantee.issuer, f.consumerPurchase.sale.buyer⟩

def DeclarationLink.scope (m : DeclarationLink) (f : GuaranteeContext) : Guard :=
  .check "Beleg umfasst dieselbe Garantie, den konkreten Kauf, die Ware und dieselben Beteiligten" (m == DeclarationLink.from f)

inductive RequiredContent where
  | statutoryRights | issuerContact | claimProcedure | item | guaranteeTerms
  deriving BEq, Repr

def RequiredContent.source : RequiredContent → String
  | .statutoryRights => rightsSource | .issuerContact => issuerSource | .claimProcedure => procedureSource
  | .item => goodsSource | .guaranteeTerms => termsSource

def RequiredContent.key : RequiredContent → String
  | .statutoryRights => "statutory-rights" | .issuerContact => "issuer-contact" | .claimProcedure => "claim-procedure"
  | .item => "designated-item" | .guaranteeTerms => "guarantee-terms"

def RequiredContent.description : RequiredContent → String
  | .statutoryRights => "Hinweis auf gesetzliche Mängelrechte, Unentgeltlichkeit und die unberührte Ausübung dieser Rechte"
  | .issuerContact => "Namen und Anschrift des Garantiegebers"
  | .claimProcedure => "Verfahren zur Geltendmachung durch den Verbraucher"
  | .item => "Nennung der konkret garantierten Ware"
  | .guaranteeTerms => "Bestimmungen der Garantie einschließlich Dauer und räumlichem Geltungsbereich"

private def contents : List RequiredContent := [.statutoryRights, .issuerContact, .claimProcedure, .item, .guaranteeTerms]

structure GuaranteeDocument where
  guarantee : DeclarationLink
  id : String
  legalIdentityOfThisDeclaration : Evidence := .unknown
  simpleAndUnderstandable : Evidence := .unknown
  statutoryRightsDescribed : Evidence := .unknown
  exerciseOfStatutoryRightsFreeOfCharge : Evidence := .unknown
  statutoryRightsUnaffectedByGuarantee : Evidence := .unknown
  issuerNameProperlyStated : Evidence := .unknown
  issuerAddressProperlyStated : Evidence := .unknown
  consumerClaimProcedureExplained : Evidence := .unknown
  coveredThingIdentified : Evidence := .unknown
  termsSpecified : Evidence := .unknown
  durationSpecified : Evidence := .unknown
  territorySpecified : Evidence := .unknown
  deriving Repr

def GuaranteeDocument.scope (d : GuaranteeDocument) (f : GuaranteeContext) (src : String) : Guard := .all [
  d.guarantee.scope f, .check "Geprüfte Garantieerklärung ist eindeutig bezeichnet" !d.id.isEmpty,
  .fact "Dieses Dokument ist die rechtlich zugeordnete Garantieerklärung für genau diese Garantie"
    d.legalIdentityOfThisDeclaration [src]]

def GuaranteeDocument.content (d : GuaranteeDocument) (c : RequiredContent) : Guard :=
  let src := c.source
  match c with
  | .statutoryRights => .all [
      .fact "Gesetzliche Rechte des Verbrauchers bei Mängeln sind bezeichnet" d.statutoryRightsDescribed [src],
      .fact "Unentgeltlichkeit der Inanspruchnahme dieser gesetzlichen Rechte wird ausdrücklich erläutert" d.exerciseOfStatutoryRightsFreeOfCharge [src],
      .fact "Erklärung weist ausdrücklich auf den Fortbestand der gesetzlichen Mängelrechte hin"
        d.statutoryRightsUnaffectedByGuarantee [src]]
  | .issuerContact => .all [
      .fact "Name genau des Garantiegebers wurde rechtlich verständlich genannt" d.issuerNameProperlyStated [src],
      .fact "Anschrift genau des Garantiegebers wurde rechtlich verständlich genannt" d.issuerAddressProperlyStated [src]]
  | .claimProcedure => .fact "Erforderliches Verfahren für die Geltendmachung dieser Garantie durch den Verbraucher ist beschrieben"
      d.consumerClaimProcedureExplained [src]
  | .item => .fact "Die konkret garantierte Ware ist in der Erklärung rechtlich ausreichend bezeichnet" d.coveredThingIdentified [src]
  | .guaranteeTerms => .all [
      .fact "Die weiteren Bestimmungen dieser Garantie sind eindeutig wiedergegeben" d.termsSpecified [src],
      .fact "Dauer genau dieser Garantie ist rechtlich ausreichend wiedergegeben" d.durationSpecified [src],
      .fact "Räumlicher Geltungsbereich genau dieser Garantie ist rechtlich ausreichend angegeben" d.territorySpecified [src]]

def understandableDutyRule (f : GuaranteeContext) : Branch String :=
  branch "declaration-must-be-simple-and-understandable" [understandableSource] f.subject
    "Die konkret einschlägige Verbrauchergarantieerklärung muss einfach und verständlich abgefasst sein." (f.scope understandableSource)

def understandableDeclarationRule (f : GuaranteeContext) (d : GuaranteeDocument) : Branch String :=
  let src := understandableSource
  branch "identified-declaration-is-simple-and-understandable" [src] (f.subject ++ ", Dokument " ++ d.id)
    "Die konkrete Erklärung ist nach der fallbezogenen Beurteilung einfach und verständlich abgefasst."
    (.all [f.scope src, d.scope f src, .fact "Rechtlich einschlägige Verständlichkeit und Einfachheit der Erklärung"
      d.simpleAndUnderstandable [src]])

def contentDutyRule (f : GuaranteeContext) : Branch String :=
  branch "guarantee-declaration-requires-the-listed-content" [requiredContentSource] f.subject
    "Die konkret einschlägige Verbrauchergarantieerklärung muss alle in § 479 Abs. 1 Satz 2 bezeichneten Angaben enthalten."
    (f.scope requiredContentSource)

def contentEntryRule (f : GuaranteeContext) (d : GuaranteeDocument) (c : RequiredContent) : Branch String :=
  let src := c.source
  branch ("specified-guarantee-content-" ++ c.key) [src] (f.subject ++ ", Dokument " ++ d.id)
    s!"Die konkrete Erklärung enthält im geprüften Bereich {c.description}."
    (.all [f.scope src, d.scope f src, d.content c])

def allContentsPresentRule (f : GuaranteeContext) (d : GuaranteeDocument) : Branch String :=
  branch "all-required-content-items-are-present" [requiredContentSource] (f.subject ++ ", Dokument " ++ d.id)
    "Alle fünf gesetzlich verlangten Inhaltsgruppen sind in diesem Dokument vollständig enthalten."
    (.all [f.scope requiredContentSource, d.scope f requiredContentSource, .all (contents.map d.content)])

structure DeliveryOfGoods where
  purchase : String
  thing : String
  deliveredBySeller : String
  recipient : String
  occurrence : DatedOccurrence
  actualDeliveryForThisConsumerPurchase : Evidence := .unknown
  deriving Repr

def DeliveryOfGoods.scope (d : DeliveryOfGoods) (f : GuaranteeContext) (src : String) : Guard :=
  let sale := f.consumerPurchase.sale
  .all [.check "Lieferung gehört zum bezeichneten Verbrauchskauf und seinen tatsächlichen Parteien"
    (d.purchase == sale.id && d.thing == sale.thing && d.recipient == sale.buyer && d.deliveredBySeller == sale.seller &&
      sale.conclusion.atTime ≤ d.occurrence.occurrence.atTime),
    d.occurrence.scope sale.asOf "Rechtlich zugeordnete tatsächliche Lieferung der Ware" src,
    .fact "Die konkrete Kaufsache wurde an den Verbraucher geliefert" d.actualDeliveryForThisConsumerPurchase [src]]

structure DurableMedium where
  name : String
  storesPersonallyAddressedInformation : Evidence := .unknown
  accessibleForAdequatePeriod : Evidence := .unknown
  canBeReproducedUnchanged : Evidence := .unknown
  deriving Repr

def DurableMedium.scope (m : DurableMedium) : Guard :=
  let src := durableSource
  .all [.check "Datenträger ist konkret bezeichnet" !m.name.isEmpty,
    .fact "Verbraucher kann persönlich adressierte Information aufbewahren oder speichern"
      m.storesPersonallyAddressedInformation [src],
    .fact "Information ist für einen für ihren Zweck angemessenen Zeitraum zugänglich"
      m.accessibleForAdequatePeriod [src],
    .fact "Datenträger kann die gespeicherte Information unverändert wiedergeben" m.canBeReproducedUnchanged [src]]

structure Transmission where
  guarantee : DeclarationLink
  document : String
  availableTo : String
  occurred : DatedOccurrence
  medium : DurableMedium
  attributableToGuarantee : Evidence := .unknown
  actuallyAvailable : Evidence := .unknown
  deriving Repr

def Transmission.identityGuard (a : Transmission) (f : GuaranteeContext) (d : GuaranteeDocument) : Guard := .all [
  a.guarantee.scope f, d.scope f durableSource,
  .check "Bereitstellung richtet sich an den Verbraucher und betrifft genau diese Garantieerklärung"
    (a.availableTo == f.consumerPurchase.sale.buyer && a.document == d.id),
  .fact "Übermittelte Erklärung stammt rechtlich von genau dem Garantiegeber oder seiner zugeordneten Person"
    a.attributableToGuarantee [durableSource]]

def Transmission.valid (a : Transmission) (f : GuaranteeContext) (d : GuaranteeDocument) (g : DeliveryOfGoods) : Guard := .all [
  a.identityGuard f d, g.scope f durableSource,
  a.occurred.scope f.consumerPurchase.sale.asOf "Tatsächliche Verfügbarkeit der Garantieerklärung" durableSource,
  .fact "Verbraucher konnte auf die Garantieerklärung konkret zugreifen" a.actuallyAvailable [durableSource],
  .check "Erklärung wird spätestens bei Lieferung derselben Ware bereitgestellt"
    (a.occurred.occurrence.atTime ≤ g.occurrence.occurrence.atTime),
  a.medium.scope]

def durableDeliveryDutyRule (f : GuaranteeContext) : Branch String :=
  branch "guarantee-document-due-on-durable-medium-at-delivery" [durableSource] f.subject
    "Die Garantieerklärung muss dem Verbraucher spätestens zum Zeitpunkt der Lieferung der Ware auf einem dauerhaften Datenträger zur Verfügung stehen."
    (f.scope durableSource)

def durableDeliveryComplianceRule (f : GuaranteeContext) (d : GuaranteeDocument) (g : DeliveryOfGoods) (a : Transmission) : Branch String :=
  branch "durable-guarantee-document-provided-by-delivery" [durableSource] (f.subject ++ ", Dokument " ++ d.id)
    "Genau die Garantieerklärung wurde dem Verbraucher nachgewiesen spätestens bei Lieferung dieser Ware auf einem dauerhaften Datenträger zur Verfügung gestellt."
    (.all [f.scope durableSource, a.valid f d g]) (some a.occurred.occurrence.atTime)

structure ManufacturerGuaranteeCase where
  context : GuaranteeContext
  durability : DurabilityCase
  claimant : String
  against : String
  legalGuaranteeCaseEstablishedIndependently : Evidence := .unknown
  deriving Repr

def ManufacturerGuaranteeCase.scopeAt (f : ManufacturerGuaranteeCase) (t : Tick) : Guard :=
  let src := minimumSource
  let d := f.durability
  let g := f.context.guarantee
  let sale := f.context.consumerPurchase.sale
  .all [f.context.scope src, d.facts.scope g src,
    .check "Haltbarkeitszusage ist die konkret zugeordnete Herstellergarantie gegenüber diesem Verbraucher"
      (g.issuerKind == .manufacturer && d.protection.issuerKind == .manufacturer && d.protection.id == g.id &&
        d.protection.issuer == g.issuer && d.protection.requirement == g.requirement &&
        sameSale d.protection.statutory.sale sale && f.claimant == sale.buyer && f.against == g.issuer &&
        (match g.requirement with | .quality _ => true | .otherThanAbsenceOfDefects _ => false)),
    .fact "Der Hersteller hat die bezeichnete Eigenschaft für diese bestimmte Dauer garantiert"
      d.specificallyProtectsContinuedQuality [src],
    .fact "Die rechtlich zutreffende Geltungsdauer dieser Herstellergarantie ist bestimmt"
      d.periodLegallyDetermined [src],
    .check "Garantiefall ist bis zum geprüften Zeitpunkt eingetreten und dieser liegt in der belegten Ereignisgeschichte"
      (d.facts.event.atTime ≤ t && t ≤ sale.asOf),
    if d.periodLegallyDetermined == .yes then
      .check "Garantiefall und Anspruchsprüfung liegen innerhalb der rechtlich bestimmten Geltungsdauer"
        (d.begins ≤ d.facts.event.atTime && t ≤ d.lastsThrough)
    else .top,
    .any [.fact "Der konkret einschlägige Garantiefall ist gesondert rechtlich festgestellt" f.legalGuaranteeCaseEstablishedIndependently [src],
      (PurchasePriceReductionAndWarranties.durabilityPresumptionOperatesRule d).guard]]

def manufacturerMinimumCureRule (f : ManufacturerGuaranteeCase) : Branch String :=
  branch "consumer-may-demand-minimum-cure-from-manufacturer" [minimumSource] f.context.subject
    "Für den konkret festgestellten Garantiefall hat der Verbraucher während der Haltbarkeitsgarantie mindestens Anspruch auf Nacherfüllung nach § 479 Abs. 3 gegen den Hersteller."
    (f.scopeAt f.context.consumerPurchase.sale.asOf)

structure ManufacturerDemand where
  guarantee : DeclarationLink
  claimant : String
  against : String
  occurred : DatedOccurrence
  legallyExercisesThisRemedy : Evidence := .unknown
  deriving Repr

def ManufacturerDemand.scope (d : ManufacturerDemand) (f : ManufacturerGuaranteeCase) : Guard :=
  let src := minimumSource
  .all [d.guarantee.scope f.context,
    .check "Bezeichnetes Nacherfüllungsverlangen stammt von diesem Verbraucher und richtet sich an diesen Hersteller"
      (d.claimant == f.claimant && d.against == f.against),
    d.occurred.scope f.context.consumerPurchase.sale.asOf "Inanspruchnahme des Herstellers für die konkrete Nacherfüllung" src,
    f.scopeAt d.occurred.occurrence.atTime,
    .fact "Das konkrete Nacherfüllungsverlangen gegenüber dem Hersteller ist rechtlich zugeordnet"
      d.legallyExercisesThisRemedy [src]]

def manufacturerCureDemandRule (f : ManufacturerGuaranteeCase) (d : ManufacturerDemand) : Branch String :=
  branch "consumer-exercised-minimum-cure-right-against-manufacturer" [minimumSource] f.context.subject
    "Der Verbraucher hat den Hersteller während der Garantie wegen dieses Nacherfüllungsanspruchs in Anspruch genommen."
    (d.scope f) (some d.occurred.occurrence.atTime)

structure ManufacturerCureFacts where
  guarantee : DeclarationLink
  actuatorAsManufacturer : String
  correctThingAndGuaranteeCase : Evidence := .unknown
  necessaryExpenses439Para2 : Evidence := .unknown
  removalOrRefitting439Para3 : Evidence := .unknown
  conformingReplacementActuallyDelivered : Evidence := .unknown
  effectiveConsumerNoticeOfDefect : Evidence := .unknown
  duringRepair : Evidence := .unknown
  refurbishedSupplyRequestedExpressly : Evidence := .unknown
  deriving Repr

def ManufacturerCureFacts.scope (c : ManufacturerCureFacts) (f : ManufacturerGuaranteeCase) : Guard := .all [
  c.guarantee.scope f.context,
  .check "Geprüft ist der Hersteller in genau dieser Verpflichtetenstellung" (c.actuatorAsManufacturer == f.against),
  .fact "Leistungsumstände gehören zu genau dieser Kaufsache, derselben Garantie und demselben erfüllten Garantiefall"
    c.correctThingAndGuaranteeCase [minimumSource]]

inductive MinimumIncident where
  | cureCosts | removalOrFitting | makeAvailable | takeBack | noUseValue | timelyAndConvenient | interimLoan | refurbishedSupply
  deriving Repr

def MinimumIncident.key : MinimumIncident → String
  | .cureCosts => "necessary-expense" | .removalOrFitting => "necessary-fitting-expense"
  | .makeAvailable => "consumer-makes-good-available" | .takeBack => "manufacturer-takes-good-back"
  | .noUseValue => "consumer-owes-no-use-value" | .timelyAndConvenient => "timely-and-convenient-manufacturer-cure"
  | .interimLoan => "free-temporary-substitute" | .refurbishedSupply => "refurbished-replacement-on-express-request"

def MinimumIncident.outcome : MinimumIncident → String
  | .cureCosts => "Der Hersteller trägt entsprechend § 439 Abs. 2 die konkret erforderlichen Nacherfüllungsaufwendungen."
  | .removalOrFitting => "Der Hersteller trägt entsprechend § 439 Abs. 3 den in dieser Konstellation rechtlich bestimmten erforderlichen Aufwand für Entfernen, Einbauen oder Anbringen."
  | .makeAvailable => "Der Verbraucher hat die Kaufsache entsprechend § 439 Abs. 5 zum Zweck der Nacherfüllung zur Verfügung zu stellen."
  | .takeBack => "Nach der bezeichneten Ersatzlieferung hat der Hersteller die ersetzte Sache entsprechend § 439 Abs. 6 Satz 2 auf eigene Kosten zurückzunehmen."
  | .noUseValue => "Für diese Ersatzlieferung sind Nutzungen entsprechend § 475 Abs. 3 Satz 1 weder herauszugeben noch durch ihren Wert zu ersetzen."
  | .timelyAndConvenient => "Ab der konkreten Mangelunterrichtung hat der Hersteller entsprechend § 475 Abs. 6 Satz 1 in angemessener Frist und ohne erhebliche Unannehmlichkeiten nachzuerfüllen. Dabei sind Art der Ware und ihr Zweck für den Verbraucher zu berücksichtigen."
  | .interimLoan => "Während der konkreten Nachbesserung darf der Hersteller kostenlos eine Ersatzware zur Verfügung stellen. Diese kann entsprechend § 475 Abs. 6 Sätze 2 und 3 überholt sein."
  | .refurbishedSupply => "Auf konkret bestätigtes ausdrückliches Verlangen des Verbrauchers kommt entsprechend § 475 Abs. 6 Satz 4 eine überholte Ersatzsache für die Nachlieferung in Betracht."

def ManufacturerCureFacts.incident (c : ManufacturerCureFacts) (i : MinimumIncident) : Guard :=
  let src := minimumSource
  match i with
  | .cureCosts => .fact "Aufwand und seine Erforderlichkeit im Nacherfüllungsverhältnis zum Hersteller nach § 439 Abs. 2" c.necessaryExpenses439Para2 [src]
  | .removalOrFitting => .fact "Von § 439 Abs. 3 sachlich, zeitlich und betragsmäßig erfasste konkrete Entfernung, Einbau oder Anbringen" c.removalOrRefitting439Para3 [src]
  | .makeAvailable => .top
  | .takeBack | .noUseValue => .fact "Im Garantiefall hat der Hersteller die konkret zugeordnete mangelfreie Ersatzsache tatsächlich geliefert"
      c.conformingReplacementActuallyDelivered [src]
  | .timelyAndConvenient => .fact "Der Verbraucher hat den Hersteller über den konkret zugeordneten Mangel rechtlich ausreichend unterrichtet"
      c.effectiveConsumerNoticeOfDefect [src]
  | .interimLoan => .fact "Die kostenlose Ersatzware betrifft gerade die Dauer der Nachbesserung in diesem Garantiefall" c.duringRepair [src]
  | .refurbishedSupply => .fact "Verbraucher hat diese überholte Ersatzware bei der konkret geprüften Nachlieferung ausdrücklich verlangt"
      c.refurbishedSupplyRequestedExpressly [src]

def manufacturerMinimumIncidentRule (f : ManufacturerGuaranteeCase) (d : ManufacturerDemand)
    (c : ManufacturerCureFacts) (i : MinimumIncident) : Branch String :=
  branch i.key [minimumSource] f.context.subject i.outcome (.all [d.scope f, c.scope f, c.incident i])

inductive WarrantyDeficit where
  | unclearDeclaration (doc : GuaranteeDocument)
  | missingContent (doc : GuaranteeDocument) (content : RequiredContent)
  | declarationNotProvided (guarantee : DeclarationLink) (goods : DeliveryOfGoods) (establishedAbsence : Evidence)
  | durableMediumFailure (doc : GuaranteeDocument) (goods : DeliveryOfGoods) (transmission : Transmission)
  | deficientManufacturerCure (case : ManufacturerGuaranteeCase) (demand : ManufacturerDemand)
      (describedFailure : String) (concreteBreach : Evidence)
  deriving Repr

def WarrantyDeficit.scope (f : GuaranteeContext) (problem : WarrantyDeficit) : Guard :=
  match problem with
  | .unclearDeclaration d => .all [d.scope f understandableSource,
    .deny (.fact "Konkret identifizierte Garantieerklärung genügt dem Maßstab der Einfachheit und Verständlichkeit"
      d.simpleAndUnderstandable [understandableSource])]
  | .missingContent d entry => .all [d.scope f entry.source, .deny (d.content entry)]
  | .declarationNotProvided g goods absence => .all [g.scope f, goods.scope f durableSource,
      .fact "Zugunsten dieses Verbrauchers ist bis zur konkreten Warenlieferung keine Garantieerklärung zur Verfügung gestellt worden"
        absence [durableSource]]
  | .durableMediumFailure d goods a => .all [a.identityGuard f d, goods.scope f durableSource,
    a.occurred.scope f.consumerPurchase.sale.asOf "Rechtlich zugeordnete Bereitstellung im geprüften Garantiefall" durableSource,
    .any [.deny a.medium.scope,
      .check "Zugeordnete Garantieerklärung wurde erst nach Lieferung bereitgestellt"
        (goods.occurrence.occurrence.atTime < a.occurred.occurrence.atTime),
      .deny (.fact "Verbraucher konnte tatsächlich auf diese Garantieerklärung zugreifen" a.actuallyAvailable [durableSource])]]
  | .deficientManufacturerCure c d description breach => .all [
    (DeclarationLink.from c.context).scope f, d.scope c,
    .check "Festgestellter Verstoß gehört zu derselben Zusage und die verletzte Mindestvorgabe ist konkret bezeichnet"
      (!description.isEmpty && c.context.guarantee.requirement == f.guarantee.requirement &&
        c.context.guarantee.undertaking == f.guarantee.undertaking),
    .fact ("Im konkreten Garantiefall wurde eine gesetzliche Mindestvorgabe verletzt (" ++ description ++ ")")
      breach [minimumSource]]

def guaranteePreservedDespiteDeficitRule (f : GuaranteeContext) (deficit : WarrantyDeficit) : Branch String :=
  let src := validitySource
  branch "underlying-guarantee-commitment-unaffected-by-listed-deficit" [src] f.subject
    "Die festgestellte Verletzung einer der vorstehenden gesetzlichen Anforderungen berührt für sich die Wirksamkeit der konkret abgegebenen Garantieverpflichtung nicht."
    (.all [f.scope src, deficit.scope f])

private def dated := ConsumerGoodsDelivery.dated
private def when (m : Std.Time.Month.Ordinal) (d : Std.Time.Day.Ordinal) : Tick :=
  (dated m d "Zeitmarke").occurrence.atTime

private def goodsPurchase := ConsumerGoodsDelivery.context
private def sale := goodsPurchase.sale
private def standardGuarantee : Guarantee :=
  ⟨⟨sale, some ConsumerGoodsDelivery.examplePurchase, .yes, .yes⟩,
    "Haltbarkeitsgarantie G", "Hersteller H", .manufacturer, .relevantAdvertising,
    (dated 9 28 "Einschlägige Werbung mit zugeordneter Garantie").occurrence,
    .quality "anhaltende Dichtigkeit", .repair, .yes, .yes⟩

private def context : GuaranteeContext := ⟨standardGuarantee, goodsPurchase, .yes⟩
private def declarationLink := DeclarationLink.from context

private def document : GuaranteeDocument := {
  guarantee := declarationLink, id := "Garantieerklärung E", legalIdentityOfThisDeclaration := .yes,
  simpleAndUnderstandable := .yes,
  statutoryRightsDescribed := .yes, exerciseOfStatutoryRightsFreeOfCharge := .yes,
  statutoryRightsUnaffectedByGuarantee := .yes, issuerNameProperlyStated := .yes, issuerAddressProperlyStated := .yes,
  consumerClaimProcedureExplained := .yes, coveredThingIdentified := .yes, termsSpecified := .yes,
  durationSpecified := .yes, territorySpecified := .yes
}

private def addressMissing := { document with issuerAddressProperlyStated := .no }
private def feeNoticeMissing := { document with exerciseOfStatutoryRightsFreeOfCharge := .no }
private def obscure := { document with simpleAndUnderstandable := .no }
private def deliver : DeliveryOfGoods := ⟨sale.id, sale.thing, sale.seller, sale.buyer,
  dated 10 10 "Kaufsache an Verbraucher geliefert", .yes⟩
private def medium : DurableMedium := ⟨"Persönlich zugängliches und speicherbares Dokument", .yes, .yes, .yes⟩
private def transmitted : Transmission := ⟨declarationLink, document.id, sale.buyer,
  dated 10 10 "Zugeordnete Garantieerklärung zur Verfügung gestellt", medium, .yes, .yes⟩
private def lateTransmission : Transmission := { transmitted with
  occurred := dated 10 11 "Erst nach der Warenlieferung bereitgestellt" }
private def volatileTransmission : Transmission := { transmitted with
  medium := ⟨"Austauschbare Portalansicht", .yes, .yes, .no⟩ }

private def guaranteeEvent := dated 10 25 "Konkrete Dichtigkeit verschlechtert sich in der Garantiedauer"
private def guaranteeCase : GuaranteeCase := ⟨standardGuarantee.id, sale.id, sale.thing, sale.buyer,
  standardGuarantee.issuer, standardGuarantee.requirement, guaranteeEvent.occurrence, .unknown⟩
private def duration : DurabilityCase := ⟨standardGuarantee, guaranteeCase, when 10 10, when 12 20, .yes, .yes, .yes, .no⟩
private def manufacturer : ManufacturerGuaranteeCase := ⟨context, duration, sale.buyer, standardGuarantee.issuer, .yes⟩
private def consideredUnderPresumption := { manufacturer with legalGuaranteeCaseEstablishedIndependently := .no }
private def expiredNow := { manufacturer with durability := { duration with lastsThrough := when 11 15 } }
private def thirdParty : ManufacturerGuaranteeCase :=
  let g := { standardGuarantee with issuerKind := .thirdParty }
  { manufacturer with context := { context with guarantee := g }, durability := { duration with protection := g } }
private def demand : ManufacturerDemand := ⟨declarationLink, sale.buyer, standardGuarantee.issuer,
  dated 11 1 "Nacherfüllungsverlangen an Hersteller", .yes⟩
private def cure : ManufacturerCureFacts := ⟨declarationLink, standardGuarantee.issuer,
  .yes, .yes, .yes, .yes, .yes, .yes, .yes⟩

private def isOpen (b : Branch String) : Bool := !b.supported && !(b.guard.established false)

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 8192 in
theorem requirementsAreDistinctAndForTheRightGuarantee :
    (understandableDutyRule context).supported = true ∧
    (contentDutyRule context).supported = true ∧
    (understandableDeclarationRule context obscure).guard.established false = true ∧
    (allContentsPresentRule context obscure).supported = true ∧
    (understandableDeclarationRule context addressMissing).supported = true ∧
    (allContentsPresentRule context addressMissing).guard.established false = true ∧
    (contentEntryRule context addressMissing .issuerContact).guard.established false = true ∧
    (contentEntryRule context feeNoticeMissing .statutoryRights).guard.established false = true ∧
    (contentEntryRule context document .claimProcedure).supported = true ∧
    (contentEntryRule context document .item).supported = true ∧
    (contentEntryRule context document .guaranteeTerms).supported = true ∧
    isOpen (contentEntryRule context { document with territorySpecified := .unknown } .guaranteeTerms) = true ∧
    (contentEntryRule context { document with guarantee := { declarationLink with guarantee := "Andere G" } }
      .guaranteeTerms).guard.established false = true := by decide

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem durableMediumRequiresThreePropertiesAndTimelyProvision :
    (durableDeliveryDutyRule context).supported = true ∧
    (durableDeliveryComplianceRule context document deliver transmitted).eventAt =
      some deliver.occurrence.occurrence.atTime ∧
    (durableDeliveryComplianceRule context document deliver lateTransmission).guard.established false = true ∧
    (durableDeliveryComplianceRule context document deliver volatileTransmission).guard.established false = true ∧
    (durableDeliveryComplianceRule context document deliver { transmitted with
      availableTo := "Dritte Person" }).guard.established false = true ∧
    (durableDeliveryComplianceRule context document deliver { transmitted with
      actuallyAvailable := .no }).guard.established false = true ∧
    isOpen (durableDeliveryComplianceRule context document deliver { transmitted with
      medium := { medium with accessibleForAdequatePeriod := .unknown } }) = true ∧
    (durableDeliveryComplianceRule context document { deliver with thing := "Andere Ware" } transmitted).guard.established false = true := by decide

set_option maxHeartbeats 5600000 in
set_option maxRecDepth 8192 in
theorem minimumCureBindsTheManufacturerForTheConcreteGuaranteeWithinItsTerm :
    (manufacturerMinimumCureRule manufacturer).supported = true ∧
    (manufacturerMinimumCureRule consideredUnderPresumption).supported = true ∧
    (manufacturerMinimumCureRule thirdParty).guard.established false = true ∧
    (manufacturerMinimumCureRule expiredNow).guard.established false = true ∧
    (manufacturerCureDemandRule expiredNow demand).eventAt = some demand.occurred.occurrence.atTime ∧
    (manufacturerCureDemandRule manufacturer { demand with against := sale.seller }).guard.established false = true ∧
    (manufacturerMinimumCureRule { manufacturer with durability := { duration with begins := when 10 26 } }).guard.established false = true ∧
    isOpen (manufacturerMinimumCureRule { manufacturer with durability := { duration with periodLegallyDetermined := .unknown } }) = true ∧
    (manufacturerMinimumCureRule { consideredUnderPresumption with
      durability := { duration with rebuttedByThisConcreteMatter := .yes } }).guard.established false = true ∧
    isOpen (manufacturerMinimumCureRule { consideredUnderPresumption with
      durability := { duration with rebuttedByThisConcreteMatter := .unknown } }) = true := by decide

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 8192 in
theorem incorporatedCureRulesHaveSeparateRequirements :
    (manufacturerMinimumIncidentRule manufacturer demand cure .cureCosts).supported = true ∧
    (manufacturerMinimumIncidentRule manufacturer demand cure .removalOrFitting).supported = true ∧
    (manufacturerMinimumIncidentRule manufacturer demand cure .makeAvailable).supported = true ∧
    (manufacturerMinimumIncidentRule manufacturer demand cure .takeBack).supported = true ∧
    (manufacturerMinimumIncidentRule manufacturer demand cure .noUseValue).supported = true ∧
    (manufacturerMinimumIncidentRule manufacturer demand cure .timelyAndConvenient).supported = true ∧
    (manufacturerMinimumIncidentRule manufacturer demand cure .interimLoan).supported = true ∧
    (manufacturerMinimumIncidentRule manufacturer demand cure .refurbishedSupply).supported = true ∧
    (manufacturerMinimumIncidentRule manufacturer demand { cure with
      conformingReplacementActuallyDelivered := .no } .takeBack).guard.established false = true ∧
    isOpen (manufacturerMinimumIncidentRule manufacturer demand { cure with
      necessaryExpenses439Para2 := .unknown } .cureCosts) = true ∧
    (manufacturerMinimumIncidentRule manufacturer demand { cure with
      refurbishedSupplyRequestedExpressly := .no } .refurbishedSupply).guard.established false = true := by decide

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 8192 in
theorem establishedFailuresDoNotDetermineSeparateValidityGrounds :
    (guaranteePreservedDespiteDeficitRule context (.unclearDeclaration obscure)).supported = true ∧
    (guaranteePreservedDespiteDeficitRule context (.missingContent addressMissing .issuerContact)).supported = true ∧
    (guaranteePreservedDespiteDeficitRule context (.declarationNotProvided declarationLink deliver .yes)).supported = true ∧
    (guaranteePreservedDespiteDeficitRule context (.durableMediumFailure document deliver lateTransmission)).supported = true ∧
    (guaranteePreservedDespiteDeficitRule context
      (.deficientManufacturerCure manufacturer demand "Anspruch auf erforderliche Aufwendungen bestritten" .yes)).supported = true ∧
    (guaranteePreservedDespiteDeficitRule context
      (.missingContent { addressMissing with guarantee := { declarationLink with guarantee := "Andere G" } } .issuerContact)).guard.established false = true ∧
    isOpen (guaranteePreservedDespiteDeficitRule context
      (.missingContent { addressMissing with issuerAddressProperlyStated := .unknown } .issuerContact)) = true := by decide

private def demo (id description : String) (findings : List (Branch String)) (issues : List String := []) : PackageCase :=
  ⟨"CG-" ++ id, description, findings, some sale.asOf, [], issues⟩

private def informationCases : List PackageCase := [
  demo "VOLLSTAENDIGE-GARANTIEERKLAERUNG" "Die verständliche Erklärung über die Garantie des bezeichneten Herstellers enthält sämtliche gesetzlich verlangten Inhalte."
    ([understandableDutyRule context, understandableDeclarationRule context document, contentDutyRule context,
      allContentsPresentRule context document] ++ (contents.map (contentEntryRule context document))),
  demo "VERSTAENDLICHKEIT-SEPARAT" "Alle vorgeschriebenen Inhaltsgruppen stehen in der Erklärung, die im Fall ausdrücklich als nicht leicht verständlich beurteilt ist."
    [understandableDeclarationRule context obscure, allContentsPresentRule context obscure,
      guaranteePreservedDespiteDeficitRule context (.unclearDeclaration obscure)],
  demo "HINWEIS-AUF-KOSTENFREIHEIT-FEHLT" "Die gesetzlichen Rechte sind angesprochen. Ihr kostenfreier Gebrauch ist in der konkreten Erklärung ausdrücklich nicht erwähnt."
    [contentEntryRule context feeNoticeMissing .statutoryRights, allContentsPresentRule context feeNoticeMissing],
  demo "ANSCHRIFT-FEHLT-GARANTIE-BLEIBT" "Trotz verständlicher Erklärung fehlt die Anschrift des Garantiegebers. Die konkret übernommene Garantie wird auf diese Verletzung hin gesondert gewürdigt."
    [understandableDeclarationRule context addressMissing, contentEntryRule context addressMissing .issuerContact,
      allContentsPresentRule context addressMissing, guaranteePreservedDespiteDeficitRule context (.missingContent addressMissing .issuerContact)],
  demo "RAEUMLICHER-GELTUNGSBEREICH-OFFEN" "Dauer und weitere Bedingungen stehen fest. Zur ausreichenden Angabe der räumlichen Geltung gibt es keinen gesicherten Befund."
    [contentEntryRule context { document with territorySpecified := .unknown } .guaranteeTerms,
      allContentsPresentRule context { document with territorySpecified := .unknown }],
  demo "ERKLAERUNG-FUER-ANDERE-GARANTIE" "Die geprüften Angaben stehen in der Erklärung über eine andere Zusage. Sie füllen die Pflicht für die konkret bezeichnete Garantie nicht aus."
    [contentEntryRule context { document with guarantee := { declarationLink with guarantee := "Andere G" } } .guaranteeTerms]]

private def deliveryCases : List PackageCase := [
  demo "DATENTRAEGER-BIS-ZUR-LIEFERUNG" "Das konkrete persönlich adressierte Dokument lässt sich speichern und unverändert wiedergeben. Es ist dem Verbraucher rechtzeitig bei der Lieferung zugänglich."
    [durableDeliveryDutyRule context, durableDeliveryComplianceRule context document deliver transmitted],
  demo "ERST-NACH-LIEFERUNG" "Das passende speicherbare Dokument war erst am Folgetag nach der Lieferung der Kaufsache tatsächlich verfügbar."
    [durableDeliveryComplianceRule context document deliver lateTransmission,
      guaranteePreservedDespiteDeficitRule context (.durableMediumFailure document deliver lateTransmission)],
  demo "VERAENDERBARE-PORTALANSICHT" "Die rechtzeitig sichtbare Portalansicht erlaubt im konkreten Fall ausdrücklich keine unveränderte Wiedergabe."
    [durableDeliveryComplianceRule context document deliver volatileTransmission,
      guaranteePreservedDespiteDeficitRule context (.durableMediumFailure document deliver volatileTransmission)],
  demo "ZUGAENGLICHKEITSDAUER-OFFEN" "Ob die persönlich adressierte Datei für einen angemessenen Zeitraum erreichbar ist, bleibt ausdrücklich ungeklärt."
    [durableDeliveryComplianceRule context document deliver
      { transmitted with medium := { medium with accessibleForAdequatePeriod := .unknown } }],
  demo "BEREITSTELLUNG-AN-FREMDE-PERSON" "Dasselbe formal passende Dokument wurde nachweisbar einer anderen Person bereitgestellt."
    [durableDeliveryComplianceRule context document deliver { transmitted with availableTo := "Dritte Person" }],
  demo "AUSDRUECKLICH-KEINE-ERKLAERUNG-BIS-LIEFERUNG" "Gerade für diese Garantie wurde dem Verbraucher bei Lieferung nach vollständiger Prüfung keine Garantieerklärung zur Verfügung gestellt."
    [durableDeliveryDutyRule context, guaranteePreservedDespiteDeficitRule context
      (.declarationNotProvided declarationLink deliver .yes)]]

private def manufacturerCases : List PackageCase := [
  demo "MINDESTANSPRUCH-GEGEN-HERSTELLER" "Der konkret zugeordnete Garantiefall betrifft die Haltbarkeitszusage des Herstellers. Die gesetzliche Mindestleistung wird innerhalb der Garantiedauer geprüft."
    [manufacturerMinimumCureRule manufacturer, manufacturerCureDemandRule manufacturer demand],
  demo "443-VERMUTUNG-TRAEGT-GARANTIEFALL" "Der exakt zugeordnete Sachmangel zeigt sich während der Haltbarkeitsgarantie. Der rechtlich relevante Gegenbeweis ist ausgeschlossen, eine eigenständige Feststellung ist nicht vorhanden."
    [PurchasePriceReductionAndWarranties.durabilityPresumptionOperatesRule duration,
      manufacturerMinimumCureRule consideredUnderPresumption],
  demo "443-VERMUTUNG-WIDERLEGT" "Ein rechtlich zugeordneter Gegenbeweis widerlegt die Vermutung gerade für diesen Garantiefall. Eine eigene Feststellung des Garantiefalls fehlt."
    [manufacturerMinimumCureRule { consideredUnderPresumption with durability := { duration with rebuttedByThisConcreteMatter := .yes } }],
  demo "VERSPRECHEN-EINES-DRITTEN" "Genau dieselbe zusätzliche Zusage stammt von einem selbständigen Drittgarantiegeber, dessen fehlende Herstellerrolle ausdrücklich feststeht."
    [PurchasePriceReductionAndWarranties.guaranteeDefinitionRule thirdParty.context.guarantee,
      manufacturerMinimumCureRule thirdParty],
  demo "IRRTUEMLICH-VERKAEUFER-IN-ANSPRUCH-GENOMMEN" "Der Verbraucher hat sich mit diesem Garantieverlangen an den Verkäufer statt an den anderen, separat bestimmten Hersteller gewandt."
    [manufacturerMinimumCureRule manufacturer, manufacturerCureDemandRule manufacturer { demand with against := sale.seller }],
  demo "BEWERTUNG-NACH-GARANTIEZEIT" "Am Bewertungstag ist die Garantiedauer abgelaufen. Das konkrete wirksame Nacherfüllungsverlangen am 1. November liegt noch in der rechtlich bestimmten Garantiedauer."
    [manufacturerMinimumCureRule expiredNow, manufacturerCureDemandRule expiredNow demand]
    ["Der Status zum Bewertungszeitpunkt erfasst die Entstehung innerhalb der Garantiedauer. Der historische Nachweis behandelt die rechtzeitige Inanspruchnahme. Späterer Fortbestand und Durchsetzbarkeit bereits entstandener Ansprüche sind gesondert zu prüfen."],
  demo "GARANTIEDAUER-NICHT-BELEGT" "Die Dauer der Herstellergarantie ist rechtlich offen. Die Eingabezeitmarken sind in diesem Fall keine festgestellten Grenzen."
    [manufacturerMinimumCureRule { manufacturer with durability := { duration with periodLegallyDetermined := .unknown } }],
  demo "EINZELNE-MINDESTEFFEKTE" "Die notwendigen Aufwendungen, Einbauumstände, konkrete Ersatzlieferung, Mangelmitteilung und Umstände der zwischenzeitlichen Nachbesserung sind für Hersteller und Kaufgegenstand jeweils festgestellt."
    ([manufacturerMinimumCureRule manufacturer] ++
      ([.cureCosts, .removalOrFitting, .makeAvailable, .takeBack, .noUseValue, .timelyAndConvenient, .interimLoan, .refurbishedSupply]
        |>.map (manufacturerMinimumIncidentRule manufacturer demand cure))),
  demo "ERSATZLIEFERUNG-FEHLT-KEIN-RUECKNAHMEZWANG" "Eine mangelfreie Ersatzlieferung ist ausdrücklich ausgeblieben. Ob der geltend gemachte Aufwand erforderlich ist, wird gesondert geprüft und bleibt offen."
    [manufacturerMinimumIncidentRule manufacturer demand { cure with conformingReplacementActuallyDelivered := .no } .takeBack,
      manufacturerMinimumIncidentRule manufacturer demand { cure with necessaryExpenses439Para2 := .unknown } .cureCosts],
  demo "UEBERHOLTE-WARE-KEIN-AUSDRUECKLICHES-VERLANGEN" "Ein ausdrückliches Verlangen des Verbrauchers für die Lieferung einer überholten Ersatzware ist widerlegt. Die kostenfreie Überlassung zur Nachbesserungszeit erfüllt laut Fall die Voraussetzungen."
    [manufacturerMinimumIncidentRule manufacturer demand { cure with refurbishedSupplyRequestedExpressly := .no } .refurbishedSupply,
      manufacturerMinimumIncidentRule manufacturer demand cure .interimLoan],
  demo "ERFORDERLICHE-KOSTEN-VERWEIGERT-GARANTIE-BLEIBT" "Der Hersteller verweigert im konkret ausgelösten Garantiefall die erforderlichen Aufwendungen. Der Verstoß ist ausdrücklich festgestellt."
    [manufacturerMinimumIncidentRule manufacturer demand cure .cureCosts,
      guaranteePreservedDespiteDeficitRule context
        (.deficientManufacturerCure manufacturer demand "Anspruch auf erforderliche Aufwendungen bestritten" .yes)]]

def package : Package := {
  id := "consumer-guarantees"
  title := "Verbrauchergarantie (§ 479 BGB)"
  cases := informationCases ++ deliveryCases ++ manufacturerCases
}

end GermanLegalLean.BGB.ConsumerGuarantees
