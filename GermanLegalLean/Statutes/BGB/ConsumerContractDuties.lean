import GermanLegalLean.Statutes.BGB.ConsumerContractScope

namespace GermanLegalLean.BGB.ConsumerContractDuties

open PerformanceBreach (Occurrence Record)

abbrev generalInfoSource := "bgb.312d.1.1.general-information"
abbrev incorporatedInfoSource := "bgb.312d.1.2.incorporation"
abbrev changedInfoSource := "bgb.312d.1.2.express-change"
abbrev financeInfoSource := "bgb.312d.2.1.financial-information"
abbrev financeOnlineSource := "bgb.312d.2.2.financial-interface"
abbrev costsSource := "bgb.312e.1.additional-cost-disclosure"
abbrev paperSource := "bgb.312f.1.1.prompt-paper-document"
abbrev signedCopySource := "bgb.312f.1.1.1.signed-copy"
abbrev outsideConfirmationSource := "bgb.312f.1.1.2.outside-confirmation"
abbrev consentMediumSource := "bgb.312f.1.2.consent-durable-medium"
abbrev outsideArtSource := "bgb.312f.1.3.outside-confirmation-content"
abbrev distanceConfirmationSource := "bgb.312f.2.1.distance-confirmation"
abbrev deliveryDeadlineSource := "bgb.312f.2.1.goods-deadline"
abbrev servicesDeadlineSource := "bgb.312f.2.1.service-deadline"
abbrev distanceArtSource := "bgb.312f.2.2.distance-confirmation-content"
abbrev digitalSource := "bgb.312f.3.digital-documentation"
abbrev digitalConsentSource := "bgb.312f.3.1.early-consent"
abbrev digitalKnowledgeSource := "bgb.312f.3.2.acknowledgment"
abbrev confirmationFinanceSource := "bgb.312f.4.finance-exclusion"

abbrev rightSource := "bgb.312g.1.withdrawal-basis"
abbrev agreementSource := "bgb.312g.2.contractual-opening"
abbrev madeToOrderSource := "bgb.312g.2.1.custom-manufacture"
abbrev tailoredSource := "bgb.312g.2.1.clearly-personalised"
abbrev perishSource := "bgb.312g.2.2.perishable-goods"
abbrev expirationSource := "bgb.312g.2.2.rapid-expiration"
abbrev hygieneSource := "bgb.312g.2.3.hygiene-seal"
abbrev minglingSource := "bgb.312g.2.4.inseparable-mixing"
abbrev alcoholSource := "bgb.312g.2.5.market-alcohol"
abbrev sealedMediaSource := "bgb.312g.2.6.sealed-media"
abbrev pressSource := "bgb.312g.2.7.press-item"
abbrev subscriptionSource := "bgb.312g.2.7.subscription-exception"
abbrev marketSource := "bgb.312g.2.8.financial-market"
abbrev scheduledSource := "bgb.312g.2.9.scheduled-services"
abbrev auctionSource := "bgb.312g.2.10.public-auction"
abbrev urgentRepairSource := "bgb.312g.2.11.urgent-requested-repair"
abbrev additionalServicesSource := "bgb.312g.2.11.additional-services"
abbrev additionalGoodsSource := "bgb.312g.2.11.additional-goods"
abbrev bettingSource := "bgb.312g.2.12.betting-lottery"
abbrev telephoneBetSource := "bgb.312g.2.12.telephone-exception"
abbrev outsideBetSource := "bgb.312g.2.12.off-premises-exception"
abbrev notarisedSource := "bgb.312g.2.13.notarial-exception"
abbrev notarialFinanceSource := "bgb.312g.2.13.financial-notary-confirmation"
abbrev creditRightSource := "bgb.312g.3.1.credit-right"
abbrev kagbRightSource := "bgb.312g.3.2.kagb-right"
abbrev investmentRightSource := "bgb.312g.3.2.investment-right"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

private def identified (label id source : String) : Guard := fact source label (if id.isEmpty then .unknown else .yes)

private def observed (record : Record Occurrence) (label source : String) (asOf : Tick) : Guard :=
  record.guard label [source] (·.observed asOf label [source])

private def choice (includes : α → Bool) (unknown disputed : α) [BEq α] (actual : α) : Evidence :=
  if actual == unknown then .unknown else if actual == disputed then .disputed else if includes actual then .yes else .no

inductive InformationKind where
  | ordinary | withdrawal | outsideScope | unknown | disputed
  deriving BEq, Repr

structure InformationItem where
  id : String := ""
  kind : InformationKind := .unknown
  provided : Record Occurrence := {}
  providedInFulfilmentOfD1 : Evidence := .unknown
  expressAgreementToVary : Evidence := .unknown
  deriving Repr

structure Interface where
  id : String := ""
  partOfFinancialDistanceFormation : Evidence := .unknown
  deriving Repr

inductive CostKind where
  | freight | delivery | shipping | other | outsideScope | unknown | disputed
  deriving BEq, Repr

structure CostItem where
  id : String := ""
  kind : CostKind := .unknown
  requestedFromConsumer : Evidence := .unknown
  correctlyInformedUnder246a_1_1_1_7 : Evidence := .unknown
  deriving Repr

inductive Medium where
  | paper | other (id : String) (durable : Evidence) | notDurable | unknown | disputed
  deriving Repr

def Medium.durable (medium : Medium) (source : String) : Guard :=
  match medium with
  | .paper => fact source "Datenträger ist Papier" .yes
  | .other id assessed => .all [identified "Anderer Datenträger bezeichnet" id source,
      fact source ("Datenträger " ++ id ++ " ist rechtlich dauerhaft") assessed]
  | .notDurable => fact source "Dauerhafter Datenträger" .no
  | .unknown => fact source "Dauerhafter Datenträger" .unknown
  | .disputed => fact source "Dauerhafter Datenträger" .disputed

def Medium.outsideAccepted (medium : Medium) (consent : Evidence) : Guard :=
  match medium with
  | .paper => fact paperSource "Abschrift oder Bestätigung auf Papier" .yes
  | format => .all [format.durable consentMediumSource,
      fact consentMediumSource "Verbraucher stimmt diesem anderen dauerhaften Datenträger zu" consent]

structure GivenInformation where
  event : Occurrence
  medium : Medium := .unknown
  art246aCompleteInFulfilment : Evidence := .unknown
  deriving Repr

structure DeliveredDocument where
  event : Occurrence
  medium : Medium := .unknown
  consentToOtherDurableMedium : Evidence := .unknown
  signedByPartiesWithRecognisableIdentity : Evidence := .unknown
  reproducesContractContent : Evidence := .unknown
  statesArt246a : Evidence := .unknown
  statesPriorExpressConsent : Evidence := .unknown
  statesPriorAcknowledgment : Evidence := .unknown
  providedPromptly : Evidence := .unknown
  withinReasonableTime : Evidence := .unknown
  deriving Repr

inductive PerformanceKind where
  | goods | service | mixed | neither | unknown | disputed
  deriving BEq, Repr

structure DeliveryCaps where
  kind : PerformanceKind := .unknown
  goodsDelivery : Record Occurrence := {}
  serviceStarting : Record Occurrence := {}
  deriving Repr

def DeliveryCaps.goodsBreach (caps : DeliveryCaps) (givenAt asOf : Tick) : Guard := .all [
  fact deliveryDeadlineSource "Vertrag sieht Warenlieferung vor" (choice ([.goods, .mixed].contains ·) .unknown .disputed caps.kind),
  caps.goodsDelivery.guard "Beleg einer früheren Warenlieferung" [deliveryDeadlineSource] fun event => .all [
    event.observed asOf "Warenlieferung" [deliveryDeadlineSource],
    .check "Warenlieferung erfolgte vor der Übermittlung der Bestätigung" (event.atTime < givenAt)]]

def DeliveryCaps.serviceBreach (caps : DeliveryCaps) (givenAt asOf : Tick) : Guard := .all [
  fact servicesDeadlineSource "Vertrag sieht die Ausführung einer Dienstleistung vor" (choice ([.service, .mixed].contains ·) .unknown .disputed caps.kind),
  caps.serviceStarting.guard "Beginn der maßgeblichen Dienstleistung" [servicesDeadlineSource] fun event => .all [
    event.observed asOf "Dienstleistungsbeginn" [servicesDeadlineSource],
    .check "Dienstleistungsbeginn erfolgte spätestens bei Übermittlung der Bestätigung" (event.atTime ≤ givenAt)]]

structure DigitalDeclaration where
  event : Occurrence
  relevantExpressContent : Evidence := .unknown
  deriving Repr

structure DigitalDocumentation where
  suppliedDigitalContent327 : Evidence := .unknown
  noPhysicalMedium : Evidence := .unknown
  beforeExpiryConsent : Record DigitalDeclaration := {}
  lossAcknowledgement : Record DigitalDeclaration := {}
  implementationStarts : Record Occurrence := {}
  deriving Repr

def DigitalDocumentation.declaration (digital : DigitalDocumentation) (asOf : Tick) (consent : Bool) : Guard :=
  let (record, article, label) := if consent then
    (digital.beforeExpiryConsent, digitalConsentSource, "Ausdrückliche Zustimmung zu vorzeitigem Ausführungsbeginn") else
    (digital.lossAcknowledgement, digitalKnowledgeSource, "Bestätigung der Kenntnis vom Verlust des Widerrufsrechts mit Ausführungsbeginn")
  record.guard label [article] fun declaration => .all [
    declaration.event.observed asOf label [article], fact article label declaration.relevantExpressContent,
    .deny (digital.implementationStarts.guard "Ausführung begann spätestens mit der bezeichneten Erklärung" [article] fun start =>
      .all [start.observed asOf "Beginn der Ausführung" [article],
        .check "Beginn der Ausführung liegt vor oder auf der Zeitmarke der Erklärung" (start.atTime ≤ declaration.event.atTime)])]

def DigitalDocumentation.applies (digital : DigitalDocumentation) (asOf : Tick) : Guard := .all [
  fact digitalSource "Der Vertrag betrifft digitale Inhalte im Sinne des § 327 Abs. 2 Satz 1" digital.suppliedDigitalContent327,
  fact digitalSource "Diese Inhalte werden ohne körperlichen Datenträger bereitgestellt" digital.noPhysicalMedium,
  digital.declaration asOf true, digital.declaration asOf false]

structure Confirmations where
  previousInformation : Record GivenInformation := {}
  signedCopy : Record DeliveredDocument := {}
  confirmation : Record DeliveredDocument := {}
  deadlines : DeliveryCaps := {}
  digital : DigitalDocumentation := {}
  deriving Repr

def Confirmations.prior (state : Confirmations) (closing : Tick) (source : String) : Guard :=
  state.previousInformation.guard "Frühere vollständige Pflichtinformationen auf einem dauerhaften Datenträger" [source] fun given => .all [
    given.event.observed closing "Tatsächliche frühere Unterrichtung gegenüber dem Verbraucher" [source],
    .check "Unterrichtung erfolgte vor dem bezeichneten Vertragsschluss" (given.event.atTime < closing),
    given.medium.durable source,
    fact source "Angaben nach Art. 246a EGBGB wurden in Erfüllung von § 312d Abs. 1 vollständig mitgeteilt"
      given.art246aCompleteInFulfilment]

def Confirmations.artInConfirmation (state : Confirmations) (closing : Tick) (document : DeliveredDocument) (distance : Bool) : Guard :=
  let source := if distance then distanceArtSource else outsideArtSource
  .any [state.prior closing source, fact source "Bestätigung enthält die für diesen Vertrag erforderlichen Art.-246a-Angaben" document.statesArt246a]

def Confirmations.digitalInDocument (state : Confirmations) (asOf : Tick) (document : DeliveredDocument) : Guard := .any [
  .deny (state.digital.applies asOf),
  .all [fact digitalConsentSource "Das Dokument hält die tatsächlich erteilte vorherige ausdrückliche Zustimmung fest" document.statesPriorExpressConsent,
    fact digitalKnowledgeSource "Das Dokument hält die tatsächlich erteilte vorherige Kenntnisbestätigung fest" document.statesPriorAcknowledgment]]

inductive PressKind where
  | newspaper | magazine | illustrated | other | unknown | disputed
  deriving BEq, Repr

inductive PhysicalMediaKind where
  | soundRecording | videoRecording | software | other | unknown | disputed
  deriving BEq, Repr

structure ProductWithdrawal where
  goodsDeliveryContract : Evidence := .unknown
  notPrefabricated : Evidence := .unknown
  madeAccordingToIndividualChoice : Evidence := .unknown
  clearlyPersonalised : Evidence := .unknown
  quicklyPerishable : Evidence := .unknown
  expirationQuicklyReached : Evidence := .unknown
  hygieneSeal : Evidence := .unknown
  returnUnsuitableForHealthOrHygiene : Evidence := .unknown
  delivered : Record Occurrence := {}
  sealRemoved : Record Occurrence := {}
  inextricableMixingDueToNature : Evidence := .unknown
  mixedWithOtherGoods : Record Occurrence := {}
  physicalMedia : PhysicalMediaKind := .unknown
  sealedPackage : Evidence := .unknown
  press : PressKind := .unknown
  subscription : Evidence := .unknown
  deriving Repr

def ProductWithdrawal.goods (goods : ProductWithdrawal) (source : String) : Guard :=
  fact source "Vertrag über die Lieferung der betroffenen Ware" goods.goodsDeliveryContract

def ProductWithdrawal.madeToOrder (goods : ProductWithdrawal) : Guard := .all [goods.goods madeToOrderSource,
  fact madeToOrderSource "Die Ware ist nicht vorgefertigt" goods.notPrefabricated,
  fact madeToOrderSource "Individuelle Auswahl oder Bestimmung durch den Verbraucher ist für die Herstellung maßgeblich"
    goods.madeAccordingToIndividualChoice]

def ProductWithdrawal.tailored (goods : ProductWithdrawal) : Guard := .all [goods.goods tailoredSource,
  fact tailoredSource "Ware ist eindeutig auf persönliche Bedürfnisse des Verbrauchers zugeschnitten" goods.clearlyPersonalised]

def ProductWithdrawal.isPerishable (goods : ProductWithdrawal) : Guard :=
  .all [goods.goods perishSource, fact perishSource "Ware kann schnell verderben" goods.quicklyPerishable]

def ProductWithdrawal.expiresRapidly (goods : ProductWithdrawal) : Guard := .all [goods.goods expirationSource,
  fact expirationSource "Verfallsdatum der Ware würde schnell überschritten" goods.expirationQuicklyReached]

def ProductWithdrawal.afterDelivery (goods : ProductWithdrawal) (change : Record Occurrence)
    (asOf : Tick) (label source : String) : Guard :=
  change.guard label [source] fun altered => .all [altered.observed asOf label [source],
    goods.delivered.guard "Lieferung genau der bezeichneten Ware" [source] fun delivery => .all [
      delivery.observed asOf "Warenlieferung" [source],
      .check (label ++ " nach Lieferung") (delivery.atTime < altered.atTime)]]

def ProductWithdrawal.hygiene (goods : ProductWithdrawal) (asOf : Tick) : Guard := .all [goods.goods hygieneSource,
  fact hygieneSource "Gelieferte Ware war versiegelt" goods.hygieneSeal,
  fact hygieneSource "Aus Gesundheitsschutz- oder Hygienegründen ist die Ware zur Rückgabe ungeeignet"
    goods.returnUnsuitableForHealthOrHygiene,
  goods.afterDelivery goods.sealRemoved asOf "Entfernen derselben Versiegelung" hygieneSource]

def ProductWithdrawal.mixing (goods : ProductWithdrawal) (asOf : Tick) : Guard := .all [goods.goods minglingSource,
  fact minglingSource "Ware wurde aufgrund ihrer Beschaffenheit untrennbar mit anderen Gütern vermischt"
    goods.inextricableMixingDueToNature,
  goods.afterDelivery goods.mixedWithOtherGoods asOf "Untrennbare Vermischung genau dieser Ware" minglingSource]

def ProductWithdrawal.media (goods : ProductWithdrawal) (asOf : Tick) : Guard := .all [goods.goods sealedMediaSource,
  fact sealedMediaSource "Gelieferte Ware ist eine Tonaufnahme, Videoaufnahme oder Computersoftware"
    (choice ([.soundRecording, .videoRecording, .software].contains ·) .unknown .disputed goods.physicalMedia),
  fact sealedMediaSource "Ware war in einer versiegelten Packung" goods.sealedPackage,
  goods.afterDelivery goods.sealRemoved asOf "Entfernen der Versiegelung der Packung" sealedMediaSource]

def ProductWithdrawal.pressKind (goods : ProductWithdrawal) : Guard := .all [goods.goods pressSource,
  fact pressSource "Vertragsgegenstand sind Zeitungen, Zeitschriften oder Illustrierte"
    (choice ([.newspaper, .magazine, .illustrated].contains ·) .unknown .disputed goods.press)]

def ProductWithdrawal.pressException (goods : ProductWithdrawal) : Guard :=
  .all [goods.pressKind, .deny (fact subscriptionSource "Der geprüfte Vertrag ist ein Abonnement" goods.subscription)]

structure AlcoholOrder where
  suppliesAlcohol : Evidence := .unknown
  priceAgreedAtConclusion : Evidence := .unknown
  earliestPossibleDeliveryLegallyDeterminedDays : Option Nat := none
  currentValueDependsOnMarket : Evidence := .unknown
  traderCanInfluenceThatMarket : Evidence := .unknown
  deriving Repr

def AlcoholOrder.exception (order : AlcoholOrder) : Guard := .all [
  fact alcoholSource "Vertrag über die Lieferung alkoholischer Getränke" order.suppliesAlcohol,
  fact alcoholSource "Preis wurde bei Vertragsschluss vereinbart" order.priceAgreedAtConclusion,
  (match order.earliestPossibleDeliveryLegallyDeterminedDays with
    | none => fact alcoholSource "Rechtlich frühestmögliche Lieferung mindestens 30 Tage nach Vertragsschluss" .unknown
    | some days => .check s!"Rechtlich frühestmögliche Lieferung nach {days} Tagen erreicht 30 Tage" (30 ≤ days)),
  fact alcoholSource "Aktueller Wert hängt von Schwankungen auf dem betreffenden Markt ab" order.currentValueDependsOnMarket,
  .deny (fact alcoholSource "Unternehmer kann diese Schwankungen beeinflussen" order.traderCanInfluenceThatMarket)]

inductive MarketKind where
  | goods | nonFinancialService | financialService | stock | openInvestmentKAGB | tradableSecurity
  | currency | derivative | moneyMarketInstrument | outsideScope | unknown | disputed
  deriving BEq, Repr

structure MarketExposure where
  kind : MarketKind := .unknown
  priceDependsOnFinancialMarket : Evidence := .unknown
  traderCanInfluenceThatMarket : Evidence := .unknown
  fluctuationPossibleDuringWithdrawalPeriod : Evidence := .unknown
  deriving Repr

def MarketExposure.exception (market : MarketExposure) : Guard := .all [
  fact marketSource "Vertrag über Ware oder Dienstleistung einschließlich gesetzlich zugeordneter Finanzdienstleistung"
    (choice (· != .outsideScope) .unknown .disputed market.kind),
  fact marketSource "Preis hängt von Schwankungen auf dem Finanzmarkt ab" market.priceDependsOnFinancialMarket,
  .deny (fact marketSource "Unternehmer kann diese Schwankungen beeinflussen" market.traderCanInfluenceThatMarket),
  fact marketSource "Solche Schwankungen können innerhalb der rechtlich bestimmten Widerrufsfrist auftreten"
    market.fluctuationPossibleDuringWithdrawalPeriod]

inductive ServiceKind where
  | lodgingNotResidential | goodsCarriage | carRental | foodAndDrink | leisureService
  | dwelling | other | unknown | disputed
  deriving BEq, Repr

structure ScheduledService where
  kind : ServiceKind := .unknown
  specificDateOrPeriodAgreed : Evidence := .unknown
  deriving Repr

def ScheduledService.exception (service : ScheduledService) : Guard := .all [
  fact scheduledSource "Einschlägige Beherbergungs-, Beförderungs-, Miet-, Verpflegungs- oder Freizeitdienstleistung"
    (choice ([.lodgingNotResidential, .goodsCarriage, .carRental, .foodAndDrink, .leisureService].contains ·)
      .unknown .disputed service.kind),
  fact scheduledSource "Vertrag sieht für die Erbringung einen spezifischen Termin oder Zeitraum vor"
    service.specificDateOrPeriodAgreed]

structure Auction where
  contractConcludedThroughAuction : Evidence := .unknown
  servicesOrGoodsOfferedByBusiness : Evidence := .unknown
  consumersPhysicallyPresent : Evidence := .unknown
  physicalParticipationOpenToConsumers : Evidence := .unknown
  auctioneerConducted : Evidence := .unknown
  competingBids : Evidence := .unknown
  transparentProcedure : Evidence := .unknown
  winnerObligedToBuy : Evidence := .unknown
  deriving Repr

def Auction.exception (auction : Auction) : Guard := .all [
  fact auctionSource "Bezeichneter Vertrag in diesem Versteigerungsverfahren geschlossen" auction.contractConcludedThroughAuction,
  fact auctionSource "Unternehmer bietet dabei Verbrauchern Waren oder Dienstleistungen an" auction.servicesOrGoodsOfferedByBusiness,
  .any [fact auctionSource "Verbraucher sind bei der Versteigerung persönlich anwesend" auction.consumersPhysicallyPresent,
    fact auctionSource "Verbrauchern wird persönliche Teilnahme ermöglicht" auction.physicalParticipationOpenToConsumers],
  fact auctionSource "Versteigerer führt das Verfahren durch" auction.auctioneerConducted,
  fact auctionSource "Verfahren beruht auf konkurrierenden Geboten" auction.competingBids,
  fact auctionSource "Verfahren ist transparent" auction.transparentProcedure,
  fact auctionSource "Zuschlag verpflichtet den erfolgreichen Bieter zum Erwerb" auction.winnerObligedToBuy]

inductive RepairPart where
  | originalWork | additionalService | additionalGoods | outsideScope | unknown | disputed
  deriving BEq, Repr

structure RepairVisit where
  consumerExpresslyRequestedVisit : Evidence := .unknown
  urgentRepairOrMaintenance : Evidence := .unknown
  part : RepairPart := .unknown
  providedDuringVisit : Evidence := .unknown
  otherServiceRequestedExpressly : Evidence := .unknown
  sparePartAbsolutelyNeeded : Evidence := .unknown
  deriving Repr

def RepairVisit.core (visit : RepairVisit) : Guard := .all [
  fact urgentRepairSource "Verbraucher bat den Unternehmer ausdrücklich um den Besuch" visit.consumerExpresslyRequestedVisit,
  fact urgentRepairSource "Besuch diente nach dieser Aufforderung dringender Reparatur oder Instandhaltung" visit.urgentRepairOrMaintenance]

def RepairVisit.partIs (visit : RepairVisit) (kind : RepairPart) (source : String) : Guard :=
  fact source "Bezeichneter Prüfungsumfang gehört zu dieser Art der Leistung beim Besuch"
    (choice (· == kind) .unknown .disputed visit.part)

def RepairVisit.original (visit : RepairVisit) : Guard :=
  .all [visit.core, visit.partIs .originalWork urgentRepairSource]

def RepairVisit.includedService (visit : RepairVisit) : Guard := .all [visit.core,
  visit.partIs .additionalService additionalServicesSource,
  fact additionalServicesSource "Weitere Dienstleistung wurde bei diesem Besuch erbracht" visit.providedDuringVisit,
  fact additionalServicesSource "Verbraucher hat diese weitere Dienstleistung ausdrücklich verlangt" visit.otherServiceRequestedExpressly]

def RepairVisit.includedGoods (visit : RepairVisit) : Guard := .all [visit.core,
  visit.partIs .additionalGoods additionalGoodsSource,
  fact additionalGoodsSource "Weitere Ware wurde bei diesem Besuch geliefert" visit.providedDuringVisit,
  fact additionalGoodsSource "Ware wurde unbedingt als Ersatzteil für diese Reparatur oder Instandhaltung benötigt"
    visit.sparePartAbsolutelyNeeded]

def RepairVisit.exception (visit : RepairVisit) : Guard := .any [visit.original, visit.includedService, visit.includedGoods]

inductive BettingKind where
  | betting | lottery | other | unknown | disputed
  deriving BEq, Repr

structure Betting where
  kind : BettingKind := .unknown
  consumerDeclarationByPhone : Evidence := .unknown
  deriving Repr

def Betting.inKind (bet : Betting) : Guard := fact bettingSource "Wett- oder Lotteriedienstleistung"
  (choice ([.betting, .lottery].contains ·) .unknown .disputed bet.kind)

def Betting.byPhone (bet : Betting) : Guard :=
  fact telephoneBetSource "Der Verbraucher hat seine konkret bezeichnete Vertragserklärung telefonisch abgegeben"
    bet.consumerDeclarationByPhone

structure NotarialFinance where
  confirmation : Record Occurrence := {}
  confirmsConsumerRightsUnder312d2 : Evidence := .unknown
  deriving Repr

inductive OtherRightKind where
  | credit495 | financing506To513 | openInvestment305 | assetInvestment2d | other
  deriving BEq, Repr

structure OtherRight where
  kind : OtherRightKind
  finding : String
  appliesToThisTransaction : Evidence := .unknown
  existsUnderTheNamedStatute : Evidence := .unknown
  deriving Repr

def OtherRight.witness (right : OtherRight) (source : String) : Guard := .all [
  identified "Beleg für das vorgreifliche Widerrufsrecht bezeichnet" right.finding source,
  fact source ("Der Rechtsbeleg " ++ right.finding ++ " betrifft genau das bezeichnete Geschäft und den geprüften Umfang")
    right.appliesToThisTransaction,
  fact source "Bestehen des vorgreiflichen Rechts nach der genannten Vorschrift rechtlich festgestellt" right.existsUnderTheNamedStatute]

structure OtherRights where
  candidates : List OtherRight := []
  closed : Evidence := .unknown
  deriving Repr

def OtherRights.under (rights : OtherRights) (kind : OtherRightKind) (source : String) : Guard :=
  .any (fact source "Weitere einschlägige Rechtsfeststellung desselben Typs" (absentEvidence rights.closed) ::
    ((rights.candidates.filter (·.kind == kind)).map (·.witness source)))

structure Withdrawal where
  products : ProductWithdrawal := {}
  alcohol : AlcoholOrder := {}
  market : MarketExposure := {}
  service : ScheduledService := {}
  auction : Auction := {}
  repair : RepairVisit := {}
  betting : Betting := {}
  notary : NotarialFinance := {}
  alternatives : OtherRights := {}
  validContractualWithdrawalForThisPart : Evidence := .unknown
  deriving Repr

structure Facts where
  scope : ConsumerContractScope.Facts
  subject : String
  informationItem : InformationItem := {}
  interface : Interface := {}
  cost : CostItem := {}
  confirmations : Confirmations := {}
  withdrawal : Withdrawal := {}
  deriving Repr

def Facts.base (facts : Facts) : Guard := .all [facts.scope.base,
  .check "Genauer geprüfter Vertragsgegenstand oder Vertragsbestandteil bezeichnet" !facts.subject.isEmpty]

def Facts.distribution (facts : Facts) : Guard := .any [facts.scope.offPremises, facts.scope.distance]

def Facts.distributionForScope (facts : Facts) : Guard := .any [facts.scope.offPremisesForScope, facts.scope.distanceForScope]

def Facts.generalInformation (facts : Facts) : Guard := .all [facts.scope.channel .otherDistanceInformation,
  facts.distributionForScope, .deny facts.scope.financeKind.guard]

def Facts.withdrawalInformation (facts : Facts) : Guard := .all [facts.scope.channel .withdrawalInformation,
  facts.distributionForScope, .deny facts.scope.financeKind.guard]

def Facts.article246a (facts : Facts) (kind : InformationKind) : Guard :=
  match kind with
  | .ordinary => facts.generalInformation | .withdrawal => facts.withdrawalInformation | .outsideScope => .bottom
  | .unknown => fact generalInfoSource "Sachliche Zuordnung der Art.-246a-Angabe" .unknown
  | .disputed => fact generalInfoSource "Sachliche Zuordnung der Art.-246a-Angabe" .disputed

def Facts.recordedInformation (facts : Facts) : Guard := .all [facts.scope.closed,
  facts.article246a facts.informationItem.kind, identified "Einzelne übermittelte Information bezeichnet" facts.informationItem.id incorporatedInfoSource,
  observed facts.informationItem.provided "Unternehmer hat diese Angabe dem Verbraucher gegeben" incorporatedInfoSource facts.scope.asOf,
  fact incorporatedInfoSource "Diese konkrete Angabe wurde in Erfüllung von § 312d Abs. 1 mitgeteilt"
    facts.informationItem.providedInFulfilmentOfD1]

def Facts.expressInformationChange (facts : Facts) : Guard :=
  fact changedInfoSource "Parteien haben in diesem Umfang ausdrücklich etwas Abweichendes vereinbart"
    facts.informationItem.expressAgreementToVary

def Facts.financialInformation (facts : Facts) : Guard := .all [facts.scope.channel .financialInformation,
  facts.distributionForScope, facts.scope.financeKind.guard]

def Facts.financialOnline (facts : Facts) : Guard := .all [facts.scope.channel .otherChapter2,
  facts.scope.distanceForScope, facts.scope.financeKind.guard,
  fact financeOnlineSource "Die bezeichnete Online-Benutzeroberfläche dient dem Finanzfernabsatz"
    facts.interface.partOfFinancialDistanceFormation,
  identified "Einschlägige Online-Benutzeroberfläche bezeichnet" facts.interface.id financeOnlineSource]

def Facts.costScope (facts : Facts) : Guard := .all [facts.generalInformation, facts.scope.channel .otherChapter2,
  facts.scope.closed, identified "Genau der verlangte Kostenposten bezeichnet" facts.cost.id costsSource,
  fact costsSource "Fracht-, Liefer-, Versandkosten oder sonstige zusätzlich verlangte Kosten"
    (choice (· != .outsideScope) .unknown .disputed facts.cost.kind),
  fact costsSource "Unternehmer verlangt den Kostenposten vom Verbraucher" facts.cost.requestedFromConsumer]

def Facts.costInformed (facts : Facts) : Guard :=
  fact costsSource "Kostenposten wurde nach § 312d Abs. 1 und Art. 246a § 1 Abs. 1 Satz 1 Nr. 7 rechtlich ausreichend mitgeteilt"
    facts.cost.correctlyInformedUnder246a_1_1_1_7

def Facts.documentationScope (facts : Facts) : Guard := .all [facts.scope.channel .otherChapter2,
  facts.scope.closed, facts.distribution, .deny facts.scope.financeKind.guard]

def Facts.outsideConfirmationScope (facts : Facts) : Guard := .all [facts.documentationScope, facts.scope.offPremises]

def Facts.distanceConfirmationScope (facts : Facts) : Guard := .all [facts.documentationScope, facts.scope.distance]

def Facts.actualDocument (facts : Facts) (document : DeliveredDocument) (source : String) : Guard := .all [
  document.event.observed facts.scope.asOf "Dokument wurde dem Verbraucher zur Verfügung gestellt" [source],
  .check "Dokument wurde frühestens bei Vertragsschluss zur Verfügung gestellt"
    (facts.scope.contract.atTime ≤ document.event.atTime),
  facts.confirmations.digitalInDocument document.event.atTime document]

def Facts.outsideForm (facts : Facts) (document : DeliveredDocument) : Guard := .all [facts.actualDocument document paperSource,
  document.medium.outsideAccepted document.consentToOtherDurableMedium,
  fact paperSource "Abschrift oder Bestätigung wurde alsbald nach Vertragsschluss bereitgestellt" document.providedPromptly]

def Facts.signedCopy (facts : Facts) : Guard := .all [facts.outsideConfirmationScope,
  facts.confirmations.signedCopy.guard "Bereitgestellte Abschrift" [signedCopySource] fun copy => .all [
    facts.outsideForm copy,
    fact signedCopySource "Unterschriften der Vertragsschließenden im Vertragsdokument lassen ihre Identität erkennen"
      copy.signedByPartiesWithRecognisableIdentity]]

def Facts.outsideConfirmation (facts : Facts) : Guard := .all [facts.outsideConfirmationScope,
  facts.confirmations.confirmation.guard "Bestätigung mit dem Vertragsinhalt" [outsideConfirmationSource] fun document => .all [
    facts.outsideForm document, fact outsideConfirmationSource "Bestätigung gibt den Vertragsinhalt wieder" document.reproducesContractContent,
    facts.confirmations.artInConfirmation facts.scope.contract.atTime document false]]

def Facts.distanceConfirmation (facts : Facts) : Guard := .all [facts.distanceConfirmationScope,
  facts.confirmations.confirmation.guard "Bestätigung mit dem Vertragsinhalt" [distanceConfirmationSource] fun document => .all [
    facts.actualDocument document distanceConfirmationSource,
    fact distanceConfirmationSource "Bestätigung gibt den Vertragsinhalt wieder" document.reproducesContractContent,
    document.medium.durable distanceConfirmationSource,
    fact distanceConfirmationSource "Angemessene Frist nach Vertragsschluss eingehalten" document.withinReasonableTime,
    .deny (facts.confirmations.deadlines.goodsBreach document.event.atTime facts.scope.asOf),
    .deny (facts.confirmations.deadlines.serviceBreach document.event.atTime facts.scope.asOf),
    facts.confirmations.artInConfirmation facts.scope.contract.atTime document true]]

def Facts.rightBasis (facts : Facts) : Guard := .all [facts.scope.channel .withdrawal, facts.scope.closed, facts.distribution]

def Facts.ordinaryRightBasis (facts : Facts) : Guard := .all [facts.rightBasis, .deny facts.scope.travelContract]

def Facts.notaryRightsConfirmed (facts : Facts) : Guard := .all [
  observed facts.withdrawal.notary.confirmation "Bestätigung des Notars für den konkret bezeichneten Vertrag"
    notarialFinanceSource facts.scope.asOf,
  fact notarialFinanceSource "Notar bestätigt Wahrung der Verbraucherrechte aus § 312d Abs. 2"
    facts.withdrawal.notary.confirmsConsumerRightsUnder312d2]

def Facts.notarised (facts : Facts) : Guard :=
  fact notarisedSource "Der bezeichnete Vertrag wurde notariell beurkundet" facts.scope.notary.notarised

def Facts.notaryException (facts : Facts) : Guard := .all [facts.notarised,
  .any [.deny facts.scope.distanceFinance, .all [facts.scope.distanceFinance, facts.notaryRightsConfirmed]]]

def Facts.bettingException (facts : Facts) : Guard := .all [facts.withdrawal.betting.inKind,
  .deny facts.withdrawal.betting.byPhone, .deny facts.scope.offPremises]

def Facts.listExceptions (facts : Facts) : List (String × String × String × Guard) :=
  let data := facts.withdrawal
  let goods := data.products
  let asOf := facts.scope.asOf
  [("custom-manufacture", madeToOrderSource, "individuell bestimmter Herstellung nicht vorgefertigter Ware", goods.madeToOrder),
   ("personalised", tailoredSource, "eindeutigen Zuschnitts auf persönliche Bedürfnisse", goods.tailored),
   ("perishable", perishSource, "schneller Verderblichkeit", goods.isPerishable),
   ("rapid-expiration", expirationSource, "rasch überschrittenen Verfallsdatums", goods.expiresRapidly),
   ("hygiene-seal", hygieneSource, "entfernter Versiegelung der Hygiene- oder Gesundheitsschutzware", goods.hygiene asOf),
   ("mixing", minglingSource, "untrennbarer Vermischung nach Lieferung", goods.mixing asOf),
   ("alcohol", alcoholSource, "marktbedingten Werts der alkoholischen Getränke bei späterer Lieferbarkeit", data.alcohol.exception),
   ("sealed-media", sealedMediaSource, "entfernter Packungsversiegelung der Aufnahmen oder Software", goods.media asOf),
   ("press", pressSource, "Lieferung von Presseerzeugnissen ohne Abonnement", goods.pressException),
   ("market", marketSource, "preisbestimmender, vom Unternehmer nicht beeinflussbarer Finanzmarktschwankungen", data.market.exception),
   ("scheduled-service", scheduledSource, "terminierter Dienstleistung eines erfassten Bereichs", data.service.exception),
   ("public-auction", auctionSource, "öffentlich zugänglicher Versteigerung", data.auction.exception),
   ("urgent-repair", urgentRepairSource, "ausdrücklich bestellter dringender Reparatur oder Instandhaltung", data.repair.original),
   ("requested-additional-service", additionalServicesSource, "ausdrücklich verlangter zusätzlicher Dienstleistung bei diesem Besuch", data.repair.includedService),
   ("necessary-spare-goods", additionalGoodsSource, "unbedingt benötigter Ersatzteile bei diesem Besuch", data.repair.includedGoods),
   ("betting", bettingSource, "Wett- oder Lotteriedienstleistung ohne gesetzliche Rückausnahme", facts.bettingException),
   ("notarised", notarisedSource, "notarieller Beurkundung im gesetzlichen Anwendungsbereich", facts.notaryException)]

def Facts.listedException (facts : Facts) : Guard := .any (facts.listExceptions.map fun (_, _, _, path) => path)

def Facts.creditRight (facts : Facts) : Guard := .any [
  facts.withdrawal.alternatives.under .credit495 creditRightSource,
  facts.withdrawal.alternatives.under .financing506To513 creditRightSource]

def Facts.kagbRight (facts : Facts) : Guard := .all [facts.scope.offPremises, .deny facts.scope.distance,
  facts.withdrawal.alternatives.under .openInvestment305 kagbRightSource]

def Facts.investmentRight (facts : Facts) : Guard := .all [facts.scope.offPremises,
  .deny facts.scope.distance, facts.withdrawal.alternatives.under .assetInvestment2d investmentRightSource]

def Facts.competingRight (facts : Facts) : Guard := .any [facts.creditRight, facts.kagbRight, facts.investmentRight]

def Facts.contractualWithdrawal (facts : Facts) : Guard :=
  fact agreementSource "Wirksames eigenständiges Widerrufsrecht ist für genau diesen Vertragsumfang vereinbart"
    facts.withdrawal.validContractualWithdrawalForThisPart

def Facts.statutoryWithdrawal (facts : Facts) : Guard := .all [facts.base,
  .any [.all [facts.rightBasis, facts.scope.travelWithdrawal],
    .all [facts.ordinaryRightBasis, .deny facts.listedException, .deny facts.competingRight]]]

inductive Effect where
  | duty (description : String)
  | incorporated (information : String)
  | expressVariation (information : String)
  | informationGateForCost (conditionMet : Bool) (cost : String)
  | documentaryPerformance (description : String)
  | documentaryLimit (description : String)
  | statutoryGround
  | defaultException (ground : String)
  | separateContractualRight
  | displacementByOtherRight (ground : String)
  | returnToOrdinaryReview (description : String)
  deriving Repr

def Effect.render : Effect → String
  | .duty text | .documentaryPerformance text | .documentaryLimit text | .returnToOrdinaryReview text => text
  | .incorporated information => s!"Die Angabe {information} wird im geprüften Umfang Vertragsinhalt (§ 312d Abs. 1 Satz 2)"
  | .expressVariation information => s!"Die ausdrückliche abweichende Vereinbarung verdrängt den gesetzlichen Einbezug der Angabe {information}"
  | .informationGateForCost true cost => s!"Die Informationsbedingung des § 312e ist für {cost} erfüllt"
  | .informationGateForCost false cost => s!"Fehlende Kosteninformation sperrt das Verlangen von {cost} nach § 312e"
  | .statutoryGround => "Gesetzlicher Rechtsgrund des Widerrufs nach § 312g Abs. 1 in Verbindung mit § 355 besteht im geprüften Umfang"
  | .defaultException ground => s!"Gesetzlicher Widerrufsrechtsgrund ist im geprüften Umfang wegen {ground} nach § 312g Abs. 2 ausgeschlossen"
  | .separateContractualRight => "Für den bezeichneten Umfang ist ein gesondert vereinbartes Widerrufsrecht belegt"
  | .displacementByOtherRight ground => s!"§ 312g wird im geprüften Umfang wegen eines belegten Widerrufsrechts nach {ground} verdrängt"

def Facts.branch (facts : Facts) (id : String) (sources : List String) (effect : Effect) (path : Guard)
    (eventAt : Option Tick := none) : Branch Effect :=
  ⟨id, sources, facts.scope.contract.id ++ " / " ++ facts.subject, effect, .all [facts.base, path], eventAt⟩

def Facts.informationRules (facts : Facts) : List (Branch Effect) :=
  let givenAt := facts.informationItem.provided.selected.map (·.atTime)
  let inScope := facts.recordedInformation
  [facts.branch "general-information" [generalInfoSource]
    (.duty "Unternehmer muss über die für diesen Außen- oder Fernabsatzvertrag einschlägigen Punkte nach Art. 246a EGBGB informieren")
    facts.generalInformation,
   facts.branch "withdrawal-information" [generalInfoSource, ConsumerContractScope.retainedInfoSource]
    (.duty "Für die Widerrufsinformation sind die einzelnen Pflichten nach Art. 246a § 1 Abs. 2 und 3 EGBGB zu prüfen")
    facts.withdrawalInformation,
   facts.branch "provided-information-becomes-content" [incorporatedInfoSource]
    (.incorporated facts.informationItem.id) (.all [inScope, .deny facts.expressInformationChange]) givenAt,
   facts.branch "expressly-altered-information" [changedInfoSource]
    (.expressVariation facts.informationItem.id) (.all [inScope, facts.expressInformationChange]) givenAt,
   facts.branch "financial-information" [financeInfoSource]
    (.duty "Unternehmer muss einschlägige Finanzinformationen nach Maßgabe von Art. 246b §§ 1 bis 3 EGBGB geben")
    facts.financialInformation,
   facts.branch "financial-distance-explanations" [financeInfoSource]
    (.duty "Für den Finanzfernabsatz sind die Erläuterungen nach Art. 246b § 3 EGBGB gesondert zu prüfen")
    (.all [facts.financialInformation, facts.scope.distanceForScope]),
   facts.branch "financial-interface-design" [financeOnlineSource]
    (.duty ("Der Unternehmer muss die Oberfläche " ++ facts.interface.id ++ " nach Art. 246b § 4 EGBGB gestalten, organisieren und betreiben"))
    facts.financialOnline,
   facts.branch "disclosed-cost" [costsSource] (.informationGateForCost true facts.cost.id)
    (.all [facts.costScope, facts.costInformed]),
   facts.branch "non-disclosed-cost" [costsSource] (.informationGateForCost false facts.cost.id)
    (.all [facts.costScope, .deny facts.costInformed])]

def Facts.documentRules (facts : Facts) : List (Branch Effect) :=
  let confirmAt := facts.confirmations.confirmation.selected.map (·.event.atTime)
  let signatureAt := facts.confirmations.signedCopy.selected.map (·.event.atTime)
  let closing := facts.scope.contract.atTime
  let asOf := facts.scope.asOf
  let digital := facts.confirmations.digital
  let alteredMedium := fun (record : Record DeliveredDocument) =>
    record.guard "Bereitgestelltes Dokument auf anderem dauerhaften Datenträger" [consentMediumSource] fun document =>
      match document.medium with
      | .other _ _ => .all [facts.actualDocument document consentMediumSource,
          document.medium.outsideAccepted document.consentToOtherDurableMedium]
      | .unknown => fact consentMediumSource "Anderer dauerhafter Datenträger" .unknown
      | .disputed => fact consentMediumSource "Anderer dauerhafter Datenträger" .disputed
      | _ => .bottom
  let capViolation := fun (goods : Bool) => facts.confirmations.confirmation.guard
    "Tatsächlich übermittelte Fernabsatzbestätigung" [distanceConfirmationSource] fun document => .all [
      document.event.observed asOf "Fernabsatzbestätigung übermittelt" [distanceConfirmationSource],
      if goods then facts.confirmations.deadlines.goodsBreach document.event.atTime asOf
        else facts.confirmations.deadlines.serviceBreach document.event.atTime asOf]
  [facts.branch "outside-paper-duty" [paperSource]
    (.duty "Beim Außergeschäft ist alsbald eine geeignete unterzeichnete Abschrift oder eine Inhaltsbestätigung grundsätzlich auf Papier bereitzustellen")
    facts.outsideConfirmationScope,
   facts.branch "outside-copy-provided" [signedCopySource]
    (.documentaryPerformance "Formgerechte Abschrift mit erkennbaren Unterschriften ist alsbald zur Verfügung gestellt")
    facts.signedCopy signatureAt,
   facts.branch "outside-confirmation-provided" [outsideConfirmationSource]
    (.documentaryPerformance "Form- und inhaltsgerechte Bestätigung des Außergeschäfts ist alsbald zur Verfügung gestellt")
    facts.outsideConfirmation confirmAt,
   facts.branch "other-durable-medium-consented" [consentMediumSource]
    (.returnToOrdinaryReview "Zustimmung erlaubt für das bezeichnete Dokument den anderen dauerhaften Datenträger")
    (.all [facts.outsideConfirmationScope, .any [alteredMedium facts.confirmations.signedCopy,
      alteredMedium facts.confirmations.confirmation]]),
   facts.branch "outside-confirmation-article-246a" [outsideArtSource]
    (.duty "Eine Bestätigung des Außergeschäfts muss die erforderlichen Angaben nach Art. 246a EGBGB enthalten")
    (.all [facts.outsideConfirmationScope, .deny (facts.confirmations.prior closing outsideArtSource)]),
   facts.branch "outside-article-246a-already-given" [outsideArtSource]
    (.documentaryLimit "Für die Bestätigung des Außergeschäfts sind die bereits ordnungsgemäß dauerhaft übermittelten Art.-246a-Angaben nicht erneut erforderlich")
    (.all [facts.outsideConfirmationScope, facts.confirmations.prior closing outsideArtSource]),
   facts.branch "distance-confirmation-duty" [distanceConfirmationSource, deliveryDeadlineSource, servicesDeadlineSource]
    (.duty "Vertragsbestätigung im Fernabsatz innerhalb angemessener Frist auf dauerhaftem Datenträger. Äußerste Grenzen sind der Zeitpunkt der Warenlieferung und der Zeitpunkt vor Dienstleistungsbeginn")
    facts.distanceConfirmationScope,
   facts.branch "distance-confirmation-provided" [distanceConfirmationSource]
    (.documentaryPerformance "Form-, inhalts- und fristgerechte Bestätigung des Fernabsatzvertrags wurde bereitgestellt")
    facts.distanceConfirmation confirmAt,
   facts.branch "confirmation-after-goods-delivery" [deliveryDeadlineSource]
    (.documentaryLimit "Übermittlung nach Warenlieferung verfehlt die äußerste Bestätigungsfrist")
    (.all [facts.distanceConfirmationScope, capViolation true]) confirmAt,
   facts.branch "confirmation-at-or-after-service-start" [servicesDeadlineSource]
    (.documentaryLimit "Übermittlung bei oder nach Leistungsbeginn verfehlt die äußerste Bestätigungsfrist")
    (.all [facts.distanceConfirmationScope, capViolation false]) confirmAt,
   facts.branch "distance-confirmation-article-246a" [distanceArtSource]
    (.duty "Bestätigung des Fernabsatzvertrags muss die erforderlichen Angaben nach Art. 246a EGBGB enthalten")
    (.all [facts.distanceConfirmationScope, .deny (facts.confirmations.prior closing distanceArtSource)]),
   facts.branch "distance-article-246a-already-given" [distanceArtSource]
    (.documentaryLimit "Bestätigung des Fernabsatzvertrags kann die bereits ordnungsgemäß dauerhaft mitgeteilten Art.-246a-Angaben weglassen")
    (.all [facts.distanceConfirmationScope, facts.confirmations.prior closing distanceArtSource]),
   facts.branch "document-digital-consent-and-acknowledgement" [digitalSource, digitalConsentSource, digitalKnowledgeSource]
    (.duty "Abschrift oder Bestätigung muss die vor Ausführung erklärte ausdrückliche Zustimmung und die bestätigte Kenntnis des drohenden Widerrufsverlusts festhalten")
    (.all [facts.documentationScope, digital.applies asOf]),
   facts.branch "no-312f-for-finance" [confirmationFinanceSource]
    (.documentaryLimit "§ 312f gilt für den bezeichneten Finanzdienstleistungsvertrag nicht")
    (.all [facts.scope.channel .otherChapter2, facts.scope.closed, facts.distribution, facts.scope.financeKind.guard])]

def Facts.withdrawalRules (facts : Facts) : List (Branch Effect) :=
  let data := facts.withdrawal
  let basis := facts.ordinaryRightBasis
  let requested : RepairPart → String → Evidence → Guard := fun kind source merit => .all [
    basis, data.repair.core, data.repair.partIs kind source,
    fact source "Konkrete weitere Leistung beim bezeichneten Besuch erbracht" data.repair.providedDuringVisit,
    .deny (fact source "Besondere Voraussetzung für Einbezug der zusätzlichen Leistung in die Reparaturausnahme erfüllt" merit)]
  let examples : List (String × String × String × Guard) := [
    ("press-subscription", subscriptionSource, "Das Abonnement fällt aus der Ausnahme für Presseerzeugnisse heraus",
      .all [data.products.pressKind, fact subscriptionSource "Der Vertrag betrifft ein Abonnement" data.products.subscription]),
    ("bet-by-consumer-phone", telephoneBetSource, "Die telefonische Vertragserklärung des Verbrauchers nimmt den Fall aus der Wettdienstleistungs- oder Lotterieausnahme heraus",
      .all [data.betting.inKind, data.betting.byPhone]),
    ("bet-outside", outsideBetSource, "Außergeschäftsvertrag über Wett- oder Lotteriedienstleistung fällt aus dieser Ausnahme heraus",
      .all [data.betting.inKind, facts.scope.offPremises])]
  [facts.branch "statutory-withdrawal-ground" [rightSource] .statutoryGround facts.statutoryWithdrawal,
   facts.branch "contractual-withdrawal" [agreementSource] .separateContractualRight
     (.all [facts.rightBasis, facts.contractualWithdrawal]),
   facts.branch "possible-contractual-override" [agreementSource]
     (.returnToOrdinaryReview "Für die Fallgruppe des § 312g Abs. 2 greift das gesondert vereinbarte Widerrufsrecht")
     (.all [basis, facts.listedException, facts.contractualWithdrawal]),
   facts.branch "repair-additional-service-not-requested" [additionalServicesSource]
     (.returnToOrdinaryReview "Die beim Besuch erbrachte weitere Dienstleistung war nicht ausdrücklich verlangt und fällt aus der Reparaturausnahme heraus")
     (requested .additionalService additionalServicesSource data.repair.otherServiceRequestedExpressly),
   facts.branch "repair-goods-not-necessary-spares" [additionalGoodsSource]
     (.returnToOrdinaryReview "Die gelieferte zusätzliche Ware wird nicht unbedingt als Ersatzteil benötigt und fällt aus der Reparaturausnahme heraus")
     (requested .additionalGoods additionalGoodsSource data.repair.sparePartAbsolutelyNeeded),
   facts.branch "notarial-financial-rights-confirmed" [notarialFinanceSource]
     (.defaultException "notariell bestätigter Wahrung der Rechte aus § 312d Abs. 2 im Finanzfernabsatz")
     (.all [basis, facts.notarised, facts.scope.distanceFinance, facts.notaryRightsConfirmed, .deny facts.contractualWithdrawal]),
   facts.branch "notarial-financial-rights-not-confirmed" [notarialFinanceSource]
     (.returnToOrdinaryReview "Ohne bestätigte Wahrung der Rechte aus § 312d Abs. 2 sperrt die Beurkundung allein diesen Finanzfernabsatzwiderruf nicht")
     (.all [basis, facts.notarised, facts.scope.distanceFinance, .deny facts.notaryRightsConfirmed]),
   facts.branch "credit-right-priority" [creditRightSource] (.displacementByOtherRight "§ 495 oder §§ 506 bis 513 BGB")
     (.all [basis, facts.creditRight]),
   facts.branch "kagb-right-priority" [kagbRightSource] (.displacementByOtherRight "§ 305 Abs. 1 bis 6 KAGB")
     (.all [basis, facts.kagbRight]),
   facts.branch "investment-right-priority" [investmentRightSource] (.displacementByOtherRight "§ 2d Abs. 1 bis 5 VermAnlG")
     (.all [basis, facts.investmentRight])] ++
  examples.map (fun (id, source, effect, guard) => facts.branch id [source]
    (.returnToOrdinaryReview effect) (.all [basis, guard])) ++
  facts.listExceptions.map fun (id, source, reason, guard) => facts.branch ("withdrawal-exception-" ++ id) [source, agreementSource]
    (.defaultException reason) (.all [basis, guard, .deny facts.contractualWithdrawal])

def Facts.rules (facts : Facts) : List (Branch Effect) :=
  facts.informationRules ++ facts.documentRules ++ facts.withdrawalRules

def Facts.hasFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && rule.supported

def Facts.openFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && !rule.supported && !rule.guard.established false

theorem ordinary_withdrawal_semantics (facts : Facts) :
    facts.statutoryWithdrawal.established = true ↔ facts.base.Holds true ∧
      ((facts.rightBasis.Holds true ∧ facts.scope.travelWithdrawal.Holds true) ∨
        (facts.ordinaryRightBasis.Holds true ∧ facts.listedException.Holds false ∧ facts.competingRight.Holds false)) :=
  Guard.established_iff _ _

namespace Examples

def seen (label : String) (tick : Tick) : Occurrence := ⟨label, tick, .yes⟩
def noted (item : α) : Record α := ⟨some item, .yes⟩
def absent : Record α := { closed := .yes }

def base : Facts := {
  scope := ConsumerContractScope.Examples.closeOnline
  subject := "Leistung oder Kostenposten des Vertrags K"
  cost := ⟨"Lieferzuschlag", .outsideScope, .no, .unknown⟩
  confirmations := {
    signedCopy := absent, confirmation := absent, previousInformation := absent
    deadlines := ⟨.neither, absent, absent⟩
    digital := ⟨.no, .no, absent, absent, absent⟩ }
  withdrawal := {
    products := {
      goodsDeliveryContract := .no, notPrefabricated := .no, madeAccordingToIndividualChoice := .no,
      clearlyPersonalised := .no, quicklyPerishable := .no, expirationQuicklyReached := .no,
      hygieneSeal := .no, returnUnsuitableForHealthOrHygiene := .no, delivered := absent, sealRemoved := absent,
      inextricableMixingDueToNature := .no, mixedWithOtherGoods := absent, physicalMedia := .other,
      sealedPackage := .no, press := .other, subscription := .no }
    alcohol := ⟨.no, .no, none, .no, .no⟩, market := ⟨.outsideScope, .no, .no, .no⟩,
    service := ⟨.other, .no⟩, auction := ⟨.no, .no, .no, .no, .no, .no, .no, .no⟩,
    repair := ⟨.no, .no, .outsideScope, .no, .no, .no⟩, betting := ⟨.other, .no⟩,
    notary := ⟨absent, .no⟩, alternatives := { closed := .yes }, validContractualWithdrawalForThisPart := .no } }

def outside : Facts := { base with scope := ConsumerContractScope.Examples.atOutside }
def rented : Facts := { base with scope := ConsumerContractScope.Examples.noViewing }

def finance : Facts := { base with
  scope := ConsumerContractScope.Examples.finance .credit
  interface := ⟨"Online-Antragsoberfläche F", .yes⟩ }

def financeOutside : Facts := { finance with scope := { outside.scope with financeKind := .credit } }

def repeatedFinance : Facts := { finance with
  scope := ConsumerContractScope.Examples.finance .credit (.laterWithoutArrangement 6 .yes .no) }

def infoTransmission (varied : Evidence) (itemKind : InformationKind := .ordinary) (facts : Facts := base) : Facts :=
  { facts with informationItem := ⟨"Lieferzeitangabe", itemKind, noted (seen "Angabe übermittelt" 12), .yes, varied⟩ }

def cost (informed : Evidence) (facts : Facts := base) : Facts :=
  { facts with cost := ⟨"Frachtabgabe A", .freight, .yes, informed⟩ }

def sent (medium : Medium := .paper) (tick : Tick := 18) : DeliveredDocument := {
  event := seen "Dokument zur Verfügung gestellt" tick, medium, consentToOtherDurableMedium := .no,
  signedByPartiesWithRecognisableIdentity := .yes, reproducesContractContent := .yes, statesArt246a := .yes,
  statesPriorExpressConsent := .no, statesPriorAcknowledgment := .no, providedPromptly := .yes,
  withinReasonableTime := .yes }

def copy (document : DeliveredDocument) : Facts := { outside with
  confirmations := { outside.confirmations with signedCopy := noted document } }

def confirmation (facts : Facts) (document : DeliveredDocument) : Facts := { facts with
  confirmations := { facts.confirmations with confirmation := noted document } }

def withPrior (facts : Facts) (time : Tick) (medium : Medium) : Facts := { facts with
  confirmations := { facts.confirmations with
    previousInformation := noted ⟨seen "Alle Angaben dem Verbraucher bereitgestellt" time, medium, .yes⟩ } }

def confirmGoodsAt (tick : Tick) : Facts := { confirmation base (sent) with
  confirmations := { (confirmation base (sent)).confirmations with
    deadlines := ⟨.goods, noted (seen "Ware angekommen" tick), absent⟩ } }

def confirmServiceAt (tick : Tick) : Facts := { confirmation base (sent) with
  confirmations := { (confirmation base (sent)).confirmations with
    deadlines := ⟨.service, absent, noted (seen "Dienstleistung begonnen" tick)⟩ } }

def noRepeatedInfo (facts : Facts := base) : Facts :=
  confirmation facts { (sent) with statesArt246a := .no }

def digitalDoc (recordedConsent recordedKnowledge : Evidence) (sentAt : Tick := 18) : Facts :=
  let facts := confirmation base { (sent .paper sentAt) with
    statesPriorExpressConsent := recordedConsent, statesPriorAcknowledgment := recordedKnowledge }
  { facts with confirmations := { facts.confirmations with digital :=
    ⟨.yes, .yes, noted ⟨seen "Vorzeitiger Beginn ausdrücklich gewünscht" 16, .yes⟩,
      noted ⟨seen "Kenntnis vom Widerrufsverlust bestätigt" 17, .yes⟩, noted (seen "Ausführung begonnen" 21)⟩ } }

def products : ProductWithdrawal := { base.withdrawal.products with goodsDeliveryContract := .yes }

def productCase (input : ProductWithdrawal) : Facts := { base with withdrawal := { base.withdrawal with products := input } }

def customGoods : Facts := productCase { products with notPrefabricated := .yes, madeAccordingToIndividualChoice := .yes }
def tailoredGoods : Facts := productCase { products with clearlyPersonalised := .yes }

def hygiene (affected : Evidence) (unsealedAt : Tick) (asOf : Tick := 30) : Facts :=
  let facts := productCase { products with
    hygieneSeal := .yes
    returnUnsuitableForHealthOrHygiene := affected
    delivered := noted (seen "Hygieneware geliefert" 18)
    sealRemoved := noted (seen "Siegel entfernt" unsealedAt) }
  { facts with scope := { facts.scope with asOf } }

def mixture (inextricable : Evidence) (mixAt : Tick) : Facts :=
  productCase { products with
    inextricableMixingDueToNature := inextricable
    delivered := noted (seen "Ware geliefert" 18)
    mixedWithOtherGoods := noted (seen "Mischung mit anderer Ware" mixAt) }

def sealedMedia (kind : PhysicalMediaKind) (unsealedAt : Tick) : Facts :=
  productCase { products with
    physicalMedia := kind
    sealedPackage := .yes
    delivered := noted (seen "Versiegelte Packung geliefert" 18)
    sealRemoved := noted (seen "Packung entsiegelt" unsealedAt) }

def press (kind : PressKind) (subscription : Evidence) : Facts :=
  productCase { products with press := kind, subscription }

def alcohol (days : Option Nat) : Facts := { base with withdrawal := { base.withdrawal with
  alcohol := ⟨.yes, .yes, days, .yes, .no⟩ } }

def market (kind : MarketKind) (inPeriod : Evidence) : Facts := { base with withdrawal := { base.withdrawal with
  market := ⟨kind, .yes, .no, inPeriod⟩ } }

def scheduled (kind : ServiceKind) (specific : Evidence) : Facts := { base with withdrawal := { base.withdrawal with
  service := ⟨kind, specific⟩ } }

def auction (attendance permissible : Evidence) : Facts := { base with withdrawal := { base.withdrawal with
  auction := ⟨.yes, .yes, attendance, permissible, .yes, .yes, .yes, .yes⟩ } }

def repair (part : RepairPart) (merit : Evidence := .yes) : Facts := { outside with withdrawal := { outside.withdrawal with
  repair := ⟨.yes, .yes, part, .yes, merit, merit⟩ } }

def bet (kind : BettingKind) (phone : Evidence) (facts : Facts := base) : Facts := { facts with
  withdrawal := { facts.withdrawal with betting := ⟨kind, phone⟩ } }

def notarised (facts : Facts) (confirmation : Record Occurrence) (bearsRights : Evidence) : Facts := { facts with
  scope := { facts.scope with notary := ⟨.yes, .no, .no, .no⟩ }
  withdrawal := { facts.withdrawal with notary := ⟨confirmation, bearsRights⟩ } }

def withOtherRight (facts : Facts) (kind : OtherRightKind) (rightExists : Evidence) : Facts := { facts with
  withdrawal := { facts.withdrawal with alternatives := ⟨[⟨kind, "Fallbezogener externer Beleg B", .yes, rightExists⟩], .yes⟩ } }

def travel : Facts := { customGoods with
  scope := ConsumerContractScope.Examples.packageTravel .package651a .yes .yes .no }

end Examples

open Examples

theorem information_keeps_narrow_scope_and_express_change :
    base.generalInformation.established = true ∧ rented.generalInformation.established false = true ∧
    rented.withdrawalInformation.established = true ∧
    (infoTransmission .no).hasFinding "provided-information-becomes-content" = true ∧
    (infoTransmission .yes).hasFinding "expressly-altered-information" = true ∧
    (infoTransmission .unknown).openFinding "provided-information-becomes-content" = true := by decide

theorem finance_information_and_interface_differ :
    finance.financialInformation.established = true ∧ financeOutside.financialInformation.established = true ∧
    financeOutside.financialOnline.established false = true ∧ finance.generalInformation.established false = true ∧
    repeatedFinance.financialInformation.established false = true ∧ repeatedFinance.financialOnline.established = true ∧
    (confirmation finance (sent)).distanceConfirmation.established false = true := by decide

theorem extra_cost_information_is_one_condition :
    (cost .no).hasFinding "non-disclosed-cost" = true ∧ (cost .yes).hasFinding "disclosed-cost" = true ∧
    (cost .unknown).openFinding "non-disclosed-cost" = true ∧ (cost .no rented).hasFinding "non-disclosed-cost" = false := by decide

theorem outside_document_form_and_content :
    (copy (sent)).signedCopy.established = true ∧
    (copy { (sent) with signedByPartiesWithRecognisableIdentity := .no }).signedCopy.established false = true ∧
    (confirmation outside (sent (.other "PDF" .yes))).outsideConfirmation.established false = true ∧
    (confirmation outside { (sent (.other "PDF" .yes)) with consentToOtherDurableMedium := .yes }).outsideConfirmation.established = true ∧
    (withPrior (noRepeatedInfo outside) 12 .paper).outsideConfirmation.established = true := by decide

theorem last_moment_goods_and_services_differ :
    (confirmGoodsAt 18).distanceConfirmation.established = true ∧
    (confirmGoodsAt 17).distanceConfirmation.established false = true ∧
    (confirmServiceAt 19).distanceConfirmation.established = true ∧
    (confirmServiceAt 18).distanceConfirmation.established false = true := by decide

theorem prior_durable_information_is_particular_and_earlier :
    (withPrior (noRepeatedInfo) 12 .paper).distanceConfirmation.established = true ∧
    (withPrior (noRepeatedInfo) 14 .paper).distanceConfirmation.established false = true ∧
    (withPrior (noRepeatedInfo) 12 .notDurable).distanceConfirmation.established false = true ∧
    (confirmation base (sent (.other "Datei P" .yes))).distanceConfirmation.established = true := by decide

theorem digital_document_retains_both_earlier_declarations :
    (digitalDoc .yes .yes).distanceConfirmation.established = true ∧
    (digitalDoc .yes .no).distanceConfirmation.established false = true ∧
    (digitalDoc .no .no 15).distanceConfirmation.established = true ∧
    (digitalDoc .no .no 15).hasFinding "document-digital-consent-and-acknowledgement" = true := by decide

theorem initial_right_and_product_exclusions :
    base.statutoryWithdrawal.established = true ∧ customGoods.statutoryWithdrawal.established false = true ∧
    tailoredGoods.hasFinding "withdrawal-exception-personalised" = true ∧
    (productCase { products with quicklyPerishable := .yes }).hasFinding "withdrawal-exception-perishable" = true ∧
    (productCase { products with expirationQuicklyReached := .yes }).hasFinding "withdrawal-exception-rapid-expiration" = true := by decide

theorem removal_and_mixing_must_follow_delivery :
    (hygiene .yes 22 20).statutoryWithdrawal.established = true ∧
    (hygiene .yes 22).hasFinding "withdrawal-exception-hygiene-seal" = true ∧
    (hygiene .yes 17).statutoryWithdrawal.established = true ∧
    (hygiene .unknown 22).openFinding "statutory-withdrawal-ground" = true ∧
    (mixture .yes 19).hasFinding "withdrawal-exception-mixing" = true ∧
    (mixture .yes 17).statutoryWithdrawal.established = true ∧
    (sealedMedia .software 19).hasFinding "withdrawal-exception-sealed-media" = true ∧
    (sealedMedia .software 17).statutoryWithdrawal.established = true := by decide

theorem alcohol_threshold_and_subscription_exceptions :
    (alcohol (some 30)).hasFinding "withdrawal-exception-alcohol" = true ∧
    (alcohol (some 29)).statutoryWithdrawal.established = true ∧
    (alcohol none).openFinding "statutory-withdrawal-ground" = true ∧
    (press .newspaper .no).hasFinding "withdrawal-exception-press" = true ∧
    (press .illustrated .yes).statutoryWithdrawal.established = true := by decide

theorem market_schedule_and_auction_conditions :
    (market .openInvestmentKAGB .yes).hasFinding "withdrawal-exception-market" = true ∧
    (market .financialService .no).statutoryWithdrawal.established = true ∧
    (scheduled .lodgingNotResidential .yes).hasFinding "withdrawal-exception-scheduled-service" = true ∧
    (scheduled .dwelling .yes).statutoryWithdrawal.established = true ∧
    (scheduled .carRental .no).statutoryWithdrawal.established = true ∧
    (auction .no .yes).hasFinding "withdrawal-exception-public-auction" = true ∧
    (auction .no .no).statutoryWithdrawal.established = true := by decide

theorem repair_differentiates_additional_services_and_goods :
    (repair .originalWork).hasFinding "withdrawal-exception-urgent-repair" = true ∧
    (repair .additionalService .yes).hasFinding "withdrawal-exception-requested-additional-service" = true ∧
    (repair .additionalService .no).statutoryWithdrawal.established = true ∧
    (repair .additionalGoods .yes).hasFinding "withdrawal-exception-necessary-spare-goods" = true ∧
    (repair .additionalGoods .no).statutoryWithdrawal.established = true := by decide

theorem betting_and_financial_notarisation_exceptions_are_conditional :
    (bet .betting .no).hasFinding "withdrawal-exception-betting" = true ∧
    (bet .lottery .yes).statutoryWithdrawal.established = true ∧
    (bet .lottery .no outside).statutoryWithdrawal.established = true ∧
    (notarised base absent .no).hasFinding "withdrawal-exception-notarised" = true ∧
    (notarised finance absent .no).statutoryWithdrawal.established = true ∧
    (notarised finance (noted (seen "Notarbestätigung" 14)) .yes).hasFinding "notarial-financial-rights-confirmed" = true := by decide

theorem prior_right_requires_the_same_contract_and_form :
    (withOtherRight base .credit495 .yes).hasFinding "credit-right-priority" = true ∧
    (withOtherRight base .financing506To513 .unknown).openFinding "statutory-withdrawal-ground" = true ∧
    (withOtherRight outside .openInvestment305 .yes).hasFinding "kagb-right-priority" = true ∧
    (withOtherRight { base with scope := ConsumerContractScope.Examples.immediateApproach .yes .yes .yes false }
      .openInvestment305 .yes).statutoryWithdrawal.established = true ∧
    (withOtherRight { base with scope := ConsumerContractScope.Examples.immediateApproach .yes .yes .yes false }
      .assetInvestment2d .yes).statutoryWithdrawal.established = true ∧
    (withOtherRight base .assetInvestment2d .yes).statutoryWithdrawal.established = true ∧
    (withOtherRight outside .assetInvestment2d .yes).hasFinding "investment-right-priority" = true := by decide

theorem contractual_right_and_travel_keep_separate_routes :
    let promised : Facts := { customGoods with withdrawal := { customGoods.withdrawal with validContractualWithdrawalForThisPart := .yes } }
    promised.hasFinding "contractual-withdrawal" = true ∧ promised.hasFinding "withdrawal-exception-custom-manufacture" = false ∧
    travel.statutoryWithdrawal.established = true := by decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  ⟨"D312-" ++ id, description, facts.rules.map (·.map Effect.render), some facts.scope.asOf, [], []⟩

private def marketCases : List PackageCase :=
  ([ ("goods", MarketKind.goods), ("service", .nonFinancialService), ("finance", .financialService), ("stock", .stock),
    ("investment", .openInvestmentKAGB), ("security", .tradableSecurity), ("currency", .currency),
    ("derivative", .derivative), ("money-market", .moneyMarketInstrument)] : List (String × MarketKind)).map fun (id, kind) =>
      exampleCase ("market-" ++ id) "Preis der rechtlich bezeichneten Ware oder Dienstleistung bestimmt sich nach nicht beeinflussbarer Finanzmarktschwankung innerhalb der Widerrufsfrist." (market kind .yes)

private def scheduledCases : List PackageCase :=
  ([ ("lodging", ServiceKind.lodgingNotResidential), ("carriage", .goodsCarriage), ("car-rental", .carRental),
    ("catering", .foodAndDrink), ("leisure", .leisureService) ] : List (String × ServiceKind)).map fun (id, kind) =>
      exampleCase ("scheduled-" ++ id) "Vertrag über eine in § 312g Abs. 2 Nr. 9 benannte Dienstleistung zu verbindlich festgelegtem Termin." (scheduled kind .yes)

def package : Package := ⟨"consumer-contract-duties", "§§ 312d–312g BGB – Information, Vertragsdokumente und Widerruf",
  [exampleCase "ordinary-information" "Fernabsatz ohne Finanzdienstleistung. Art. 246a EGBGB und gewöhnlicher Widerrufsgrund." base,
   exampleCase "housing-withdrawal-information" "Wohnraummiete im Fernabsatz ohne Besichtigung. Nur gesonderte Widerrufsinformation im Rahmen von § 312 Abs. 3." rented,
   exampleCase "information-incorporated" "Individuell bezeichnete Lieferangabe wurde in Erfüllung der Informationspflicht übermittelt." (infoTransmission .no),
   exampleCase "information-altered" "Beide Seiten haben ausdrücklich eine andere Regelung für die bezeichnete Pflichtangabe getroffen." (infoTransmission .yes),
   exampleCase "information-agreement-open" "Pflichtangabe wurde gegeben. Ausdrückliche Abweichung bleibt offen." (infoTransmission .unknown),
   exampleCase "financial-info" "Finanzdienstleistung im Fernabsatz mit konkret bezeichneter Online-Oberfläche." finance,
   exampleCase "financial-info-outside" "Finanzdienstleistung außerhalb von Geschäftsräumen. Keine Pflicht für eine Online-Oberfläche aus bloßem Außergeschäft." financeOutside,
   exampleCase "financial-interface-followup" "Finanzfolgevorgang ohne Erstvereinbarung innerhalb eines Jahres. Erneute Information und Gestaltung der verwendeten Oberfläche getrennt." repeatedFinance,
   exampleCase "cost-met" "Frachtkosten in rechtlich ausreichendem Umfang vorab mitgeteilt." (cost .yes),
   exampleCase "cost-not-met" "Für diesen Frachtkostenposten ist das Fehlen der erforderlichen Information belegt." (cost .no),
   exampleCase "cost-open" "Die Art.-246a-konforme Information über den konkreten Kostenposten ist ungeklärt." (cost .unknown),
   exampleCase "outside-copy" "Unterzeichnete Abschrift des Außergeschäfts auf Papier mit erkennbaren Unterschriften." (copy (sent)),
   exampleCase "outside-copy-identity" "Abschrift auf Papier. Identität ist aus den Unterschriften nicht erkennbar." (copy { (sent) with signedByPartiesWithRecognisableIdentity := .no }),
   exampleCase "outside-confirmation" "Zeitnahe Bestätigung auf Papier gibt Vertragsinhalt und Pflichtangaben wieder." (confirmation outside (sent)),
   exampleCase "outside-pdf-consented" "Verbraucher stimmt der Übermittlung auf einem dauerhaften anderen Datenträger zu. Alle erforderlichen Angaben sind enthalten." (confirmation outside { (sent (.other "Datei P" .yes)) with consentToOtherDurableMedium := .yes }),
   exampleCase "outside-pdf-unconsented" "Identische Datei auf dauerhaftem Datenträger, Zustimmung ausdrücklich verweigert." (confirmation outside (sent (.other "Datei P" .yes))),
   exampleCase "outside-pdf-open" "Zustimmung zum anderen dauerhaften Datenträger offen." (confirmation outside { (sent (.other "Datei P" .yes)) with consentToOtherDurableMedium := .unknown }),
   exampleCase "outside-prior" "Art.-246a-Angaben waren dem Verbraucher vor Vertragsschluss auf Papier gegeben. Bestätigung wiederholt nur den Vertragsinhalt." (withPrior (noRepeatedInfo outside) 12 .paper),
   exampleCase "distance-goods-simultaneous" "Bestätigung trifft genau zur Warenlieferung in angemessener Frist ein." (confirmGoodsAt 18),
   exampleCase "distance-goods-late" "Ware war vor der Bestätigung zugestellt." (confirmGoodsAt 17),
   exampleCase "distance-before-service" "Bestätigung wurde bereits vor Beginn der Dienstleistung übermittelt." (confirmServiceAt 19),
   exampleCase "distance-at-service" "Dienstleistung beginnt zeitgleich mit Übermittlung der Bestätigung." (confirmServiceAt 18),
   exampleCase "distance-prior" "Art.-246a-Informationen sind vor dem Abschluss auf Papier gegeben und werden in der Bestätigung nicht wiederholt." (withPrior (noRepeatedInfo) 12 .paper),
   exampleCase "distance-no-prior-in-time" "Die nicht wiederholten Art.-246a-Angaben wurden erst bei Vertragsschluss gegeben." (withPrior (noRepeatedInfo) 14 .paper),
   exampleCase "distance-no-durable-prior" "Frühere Art.-246a-Information war nicht auf einem dauerhaften Datenträger." (withPrior (noRepeatedInfo) 12 .notDurable),
   exampleCase "finance-not-312f" "Finanzfernabsatz mit bereits übermittelter Bestätigung. Der §-312f-Kanal bleibt ausgeschlossen." (confirmation finance (sent)),
   exampleCase "digital-both-recorded" "Digitale Inhalte ohne körperlichen Träger. Ausdrückliche Zustimmung und bestätigte Kenntnis vor Beginn liegen vor und sind in der Bestätigung dokumentiert." (digitalDoc .yes .yes),
   exampleCase "digital-missing-note" "Beide Erklärungen sind bereits abgegeben. Das Dokument enthält die Kenntnisbestätigung nicht." (digitalDoc .yes .no),
   exampleCase "digital-later-declarations" "Das erste Dokument liegt den beiden späteren und noch vor Beginn abgegebenen Erklärungen voraus." (digitalDoc .no .no 15),
   exampleCase "custom-manufacture" "Nicht vorgefertigte Ware wird maßgeblich nach Auswahl des Verbrauchers hergestellt." customGoods,
   exampleCase "personalised" "Ware eindeutig auf die persönlichen Bedürfnisse dieses Verbrauchers zugeschnitten." tailoredGoods,
   exampleCase "rapid-perish" "Ware kann schnell verderben." (productCase { products with quicklyPerishable := .yes }),
   exampleCase "rapid-expire" "Verfallsdatum der Ware würde schnell überschritten." (productCase { products with expirationQuicklyReached := .yes }),
   exampleCase "hygiene-before-removal" "Die hygienisch ungeeignete Ware ist geliefert. Das spätere Entfernen liegt am Bewertungszeitpunkt noch in der Zukunft." (hygiene .yes 22 20),
   exampleCase "hygiene-unsealed" "Versiegelte und aus Hygienegründen zur Rückgabe ungeeignete Ware wurde nach Lieferung entsiegelt." (hygiene .yes 22),
   exampleCase "hygiene-unsealed-too-early" "Die Versiegelung wurde schon vor Lieferung entfernt." (hygiene .yes 17),
   exampleCase "hygiene-open" "Ob die entsiegelte Ware aus Hygienegründen zur Rückgabe ungeeignet ist, bleibt offen." (hygiene .unknown 22),
   exampleCase "goods-inseparably-mixed" "Ware wurde ihrer Beschaffenheit wegen nach Lieferung untrennbar mit anderen Gütern vermischt." (mixture .yes 19),
   exampleCase "goods-mixed-before-delivery" "Vermischung trat vor der Lieferung ein." (mixture .yes 17),
   exampleCase "goods-separably-mixed" "Nach Lieferung gemischte Güter sind trennbar." (mixture .no 19),
   exampleCase "alcohol-30" "Alkoholpreis steht bei Vertragsschluss fest. Frühestmögliche Lieferung nach 30 rechtlich bestimmten Tagen und aktueller marktbedingter Wert." (alcohol (some 30)),
   exampleCase "alcohol-29" "Lieferung wäre rechtlich schon nach 29 Tagen möglich." (alcohol (some 29)),
   exampleCase "alcohol-open" "Frühestmögliche rechtliche Lieferzeit bleibt offen." (alcohol none),
   exampleCase "sealed-sound" "Versiegelte Tonaufnahme wurde erst nach Lieferung geöffnet." (sealedMedia .soundRecording 19),
   exampleCase "sealed-video" "Versiegelte Videoaufnahme wurde erst nach Lieferung geöffnet." (sealedMedia .videoRecording 19),
   exampleCase "sealed-software" "Gelieferte versiegelte Softwarepackung wird nach Lieferung geöffnet." (sealedMedia .software 19),
   exampleCase "sealed-software-before" "Softwarepackung wurde vor Lieferung entsiegelt." (sealedMedia .software 17),
   exampleCase "newspaper" "Einzelausgabe einer Zeitung ohne Abonnement." (press .newspaper .no),
   exampleCase "magazine" "Einzelausgabe einer Zeitschrift ohne Abonnement." (press .magazine .no),
   exampleCase "illustrated" "Einzelausgabe einer Illustrierten ohne Abonnement." (press .illustrated .no),
   exampleCase "subscription" "Illustrierte wird im Rahmen eines Abonnements geliefert." (press .illustrated .yes),
   exampleCase "market-outside-period" "Rechtlich erhebliche Marktschwankung kann erst außerhalb der Widerrufsfrist auftreten." (market .financialService .no),
   exampleCase "scheduled-no-period" "Kraftfahrzeugvermietung ohne spezifischen Termin oder Zeitraum." (scheduled .carRental .no),
   exampleCase "scheduled-dwelling" "Die bezeichnete Unterbringung dient Wohnzwecken." (scheduled .dwelling .yes),
   exampleCase "auction-physical-access" "Verbrauchern steht persönliche Teilnahme offen. Versteigerer führt transparenten Wettbewerb mit Erwerbspflicht nach Zuschlag durch." (auction .no .yes),
   exampleCase "auction-online-only" "Gleiche Gebotsstruktur, aber Verbrauchern steht keine persönliche Anwesenheit offen." (auction .no .no),
   exampleCase "repair-core" "Ausdrückliche Besuchsbitte des Verbrauchers zur dringenden Reparatur." (repair .originalWork),
   exampleCase "repair-extra-required" "Weitere Dienstleistung wurde bei diesem Besuch auf ausdrückliches Verlangen erbracht." (repair .additionalService .yes),
   exampleCase "repair-extra-unrequested" "Die weitere Dienstleistung beim Reparaturbesuch wurde nicht verlangt." (repair .additionalService .no),
   exampleCase "repair-unavoidable-spare" "Bei diesem Besuch gelieferte Ware wurde unbedingt als Reparaturersatzteil benötigt." (repair .additionalGoods .yes),
   exampleCase "repair-additional-product" "Beim Besuch mitgelieferte Ware war kein unbedingt notwendiges Ersatzteil." (repair .additionalGoods .no),
   exampleCase "betting" "Fernabsatz über eine Wettleistung. Verbraucher gab seine Vertragserklärung ohne Telefon ab." (bet .betting .no),
   exampleCase "lottery" "Fernabsatz über eine Lotterieleistung. Verbraucher gab seine Vertragserklärung ohne Telefon ab." (bet .lottery .no),
   exampleCase "lottery-by-phone" "Der Verbraucher gab seine Vertragserklärung für die Lotterieleistung telefonisch ab." (bet .lottery .yes),
   exampleCase "lottery-outside" "Der Lotterievertrag wurde außerhalb von Geschäftsräumen geschlossen." (bet .lottery .no outside),
   exampleCase "ordinary-notary" "Freiwillig beurkundeter Fernabsatzvertrag ohne Finanzdienstleistung. Notarielle Doppelbelehrung nach § 312 Abs. 2 Nr. 1 fehlt." (notarised base absent .no),
   exampleCase "financial-notary" "Beim notariellen Finanzfernabsatz ist die Wahrung der Rechte aus § 312d Abs. 2 vom Notar bestätigt." (notarised finance (noted (seen "Bestätigung des Notars" 14)) .yes),
   exampleCase "financial-notary-no-confirmation" "Beurkundeter Finanzfernabsatz ohne Bestätigung zur Wahrung der Rechte aus § 312d Abs. 2." (notarised finance absent .no),
   exampleCase "financial-notary-open" "Notarielle Bestätigung im Finanzfernabsatz ist als offene Tatsachenfrage erfasst." (notarised finance {} .unknown),
   exampleCase "contractual-custom-goods" "Kundenspezifische Herstellung mit für denselben Umfang ausdrücklich vereinbartem Widerrufsrecht." { customGoods with withdrawal := { customGoods.withdrawal with validContractualWithdrawalForThisPart := .yes } },
   exampleCase "credit-right" "Anderes gesetzliches Verbraucherwiderrufsrecht nach § 495 für das konkrete Geschäft belegt." (withOtherRight base .credit495 .yes),
   exampleCase "financing-right" "Anderes gesetzliches Widerrufsrecht desselben Geschäfts aus dem Bereich §§ 506 bis 513 ist belegt." (withOtherRight base .financing506To513 .yes),
   exampleCase "credit-right-open" "Bestehen eines vorgreiflichen Rechts aus §§ 506 bis 513 bleibt offen." (withOtherRight base .financing506To513 .unknown),
   exampleCase "kagb-right" "Außergeschäft mit gesondert belegtem §-305-KAGB-Recht und ohne echte Fernabsatzmerkmale." (withOtherRight outside .openInvestment305 .yes),
   exampleCase "kagb-distance-referral" "Der Vertrag erfüllt beide Vertriebsmerkmale. § 305 KAGB verweist für Fernabsatz auf das BGB." (withOtherRight { base with scope := ConsumerContractScope.Examples.immediateApproach .yes .yes .yes false } .openInvestment305 .yes),
   exampleCase "asset-investment-right" "Außergeschäft mit gesondert belegtem Recht aus § 2d VermAnlG." (withOtherRight outside .assetInvestment2d .yes),
   exampleCase "asset-investment-distance-only" "Aktiver Verweis auf § 2d VermAnlG bei reinem Fernabsatz. Die Verdrängung nach § 312g Abs. 3 Nr. 2 setzt ein Außergeschäft voraus." (withOtherRight base .assetInvestment2d .yes),
   exampleCase "asset-investment-distance-referral" "Der Vertrag erfüllt beide Vertriebsmerkmale. § 2d Abs. 6 VermAnlG verweist für Fernabsatz auf das BGB." (withOtherRight { base with scope := ConsumerContractScope.Examples.immediateApproach .yes .yes .yes false } .assetInvestment2d .yes),
   exampleCase "package-travel-special" "Der erfasste Pauschalreisevertrag eröffnet nach § 312 Abs. 6 den gesonderten Anschluss an § 312g Abs. 1." travel] ++
  marketCases ++ scheduledCases⟩

end GermanLegalLean.BGB.ConsumerContractDuties
