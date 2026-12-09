import GermanLegalLean.Statutes.BGB.ConsumerContractScope
import GermanLegalLean.Statutes.BGB.Form

namespace GermanLegalLean.BGB.ElectronicConsumerContracts

open PerformanceBreach (Occurrence Record)

abbrev replacementSource := "bgb.312h.1.successive-continuing-contracts"
abbrev forwardingSource := "bgb.312h.1.1.cancellation-and-forwarding"
abbrev authorisationSource := "bgb.312h.1.2.authorisation-to-cancel"
abbrev textFormSource := "bgb.312h.1.text-form"
abbrev electronicSource := "bgb.312i.1.1.electronic-commerce"
abbrev correctionsSource := "bgb.312i.1.1.1.error-correction"
abbrev art246cSource := "bgb.312i.1.1.2.preorder-information"
abbrev confirmationSource := "bgb.312i.1.1.3.confirm-receipt"
abbrev termsSource := "bgb.312i.1.1.4.retrievable-terms"
abbrev orderAccessSource := "bgb.312i.1.2.order-access"
abbrev confirmationAccessSource := "bgb.312i.1.2.confirmation-access"
abbrev individuallySource := "bgb.312i.2.1.individual-communication"
abbrev agreementSource := "bgb.312i.2.2.nonconsumer-agreement"
abbrev otherInfoSource := "bgb.312i.3.1.further-information"
abbrev deliverySource := "bgb.312j.1.1.delivery-limitations"
abbrev paymentMethodsSource := "bgb.312j.1.1.payment-methods"
abbrev summarySource := "bgb.312j.2.1.order-summary"
abbrev expressPaymentSource := "bgb.312j.3.1.explicit-payment-confirmation"
abbrev buttonSource := "bgb.312j.3.2.payment-button"
abbrev formationSource := "bgb.312j.4.1.special-formation-condition"
abbrev individuallyJSource := "bgb.312j.5.1.individual-communication"
abbrev financialWebsiteSource := "bgb.312j.5.2.financial-website"
abbrev financialContractSource := "bgb.312j.5.2.financial-contract"

private def fact (source label : String) (value : Evidence) : Guard := .fact label value [source]

private def named (source label id : String) : Guard := fact source label (if id.isEmpty then .unknown else .yes)

inductive Delegate where
  | newEntrepreneur (party : String)
  | appointedThirdParty (party : String) (commissionedByNewEntrepreneur : Evidence)
  | different | unknown | disputed
  deriving Repr

def Delegate.guard (delegate : Delegate) (newEntrepreneur source : String) : Guard :=
  match delegate with
  | .newEntrepreneur party => .check "Beauftragter oder Bevollmächtigter ist der neue Unternehmer" (party == newEntrepreneur)
  | .appointedThirdParty party appointed => .all [
      named source "Dritte Person ist bezeichnet" party,
      fact source (party ++ " wurde vom neuen Unternehmer beauftragt") appointed]
  | .different => fact source "Empfänger des Auftrags ist der neue Unternehmer oder sein Beauftragter" .no
  | .unknown => fact source "Empfänger des Auftrags ist der neue Unternehmer oder sein Beauftragter" .unknown
  | .disputed => fact source "Empfänger des Auftrags ist der neue Unternehmer oder sein Beauftragter" .disputed

structure SwitchDeclaration where
  event : Occurrence
  declarant : String
  contractConcerned : String
  addressedOldEntrepreneur : String
  madeInConnectionWithNewContract : Evidence := .unknown
  legallyMatchesSelectedRoute : Evidence := .unknown
  delegate : Delegate := .unknown
  formEvidence : Form.DeclarationFacts := {}
  deriving Repr

def SwitchDeclaration.guard (declaration : SwitchDeclaration) (oldId oldBusiness consumer newBusiness : String)
    (asOf : Tick) (source : String) : Guard := .all [
  declaration.event.observed asOf "Kündigung oder Vollmacht wurde abgegeben" [source],
  .check "Erklärung stammt vom Verbraucher und betrifft genau das bezeichnete Altverhältnis mit seinem bisherigen Unternehmer"
    (declaration.contractConcerned == oldId && declaration.addressedOldEntrepreneur == oldBusiness && declaration.declarant == consumer),
  fact source "Erklärung wurde anlässlich der Begründung des neuen Dauerschuldverhältnisses abgegeben"
    declaration.madeInConnectionWithNewContract,
  fact source "Erklärung samt entsprechendem Auftrag oder entsprechender Vollmacht für den bezeichneten gesetzlichen Weg festgestellt"
    declaration.legallyMatchesSelectedRoute,
  declaration.delegate.guard newBusiness source]

def SwitchDeclaration.textForm (declaration : SwitchDeclaration) : Guard :=
  Form.textForm { declarations := .single declaration.formEvidence }

structure ContinuingSwitch where
  oldId : String := ""
  oldBusiness : String := ""
  oldIsContinuingContract : Evidence := .unknown
  oldExistsAtCreation : Evidence := .unknown
  oldIsBetweenCustomerAndOldEntrepreneur : Evidence := .unknown
  newIsContinuingContract : Evidence := .unknown
  newIsIntendedToReplaceOld : Evidence := .unknown
  consumerCancellationAndMandate : Record SwitchDeclaration := {}
  delegationToDeclareCancellation : Record SwitchDeclaration := {}
  deriving Repr

def ContinuingSwitch.basis (change : ContinuingSwitch) (context : ConsumerContractScope.Facts) : Guard := .all [
  context.channel .otherChapter2, context.closed, context.roles,
  named replacementSource "Altes Dauerschuldverhältnis bezeichnet" change.oldId,
  named replacementSource "Bisheriger Unternehmer bezeichnet" change.oldBusiness,
  .check "Bisheriger Unternehmer, neuer Unternehmer und Verbraucher sind verschieden"
    (change.oldBusiness != context.contract.business && change.oldBusiness != context.contract.customer &&
      change.oldId != context.contract.id),
  fact replacementSource "Altverhältnis ist ein Dauerschuldverhältnis" change.oldIsContinuingContract,
  fact replacementSource "Altverhältnis besteht bei der Begründung des neuen Schuldverhältnisses" change.oldExistsAtCreation,
  fact replacementSource "Altverhältnis besteht zwischen dem Verbraucher und dem bezeichneten anderen Unternehmer"
    change.oldIsBetweenCustomerAndOldEntrepreneur,
  fact replacementSource "Neuer Vertrag begründet ein Dauerschuldverhältnis" change.newIsContinuingContract,
  fact replacementSource "Neues Dauerschuldverhältnis soll genau dieses Altverhältnis ersetzen" change.newIsIntendedToReplaceOld]

def ContinuingSwitch.route (change : ContinuingSwitch) (cancel : Bool) : Record SwitchDeclaration :=
  if cancel then change.consumerCancellationAndMandate else change.delegationToDeclareCancellation

def ContinuingSwitch.routeGuard (change : ContinuingSwitch) (context : ConsumerContractScope.Facts) (cancel : Bool)
    (assess : SwitchDeclaration → Guard := fun _ => .top) : Guard :=
  let source := if cancel then forwardingSource else authorisationSource
  let title := if cancel then "Eigene Kündigung des Verbrauchers mit Übermittlungsauftrag" else "Vollmacht zur Erklärung der Kündigung"
  .all [change.basis context, (change.route cancel).guard title [source] fun declaration => .all [
    declaration.guard change.oldId change.oldBusiness context.contract.customer context.contract.business context.asOf source,
    assess declaration]]

inductive TransactionKind where
  | suppliesGoods | providesServices | outsideScope | unknown | disputed
  deriving Repr

def TransactionKind.qualifies : TransactionKind → Evidence
  | .suppliesGoods | .providesServices => .yes | .outsideScope => .no | .unknown => .unknown | .disputed => .disputed

inductive SurfaceKind where
  | website | application | privateChannel | other | unknown | disputed
  deriving Repr

structure Storefront where
  id : String := ""
  surface : SurfaceKind := .unknown
  offersElectronicOrdersToConsumers : Evidence := .unknown
  concernsFinancialServices : Evidence := .unknown
  deriving Repr

def Storefront.website (front : Storefront) (source : String) : Guard := .all [
  fact source "Vertriebsoberfläche ist eine Webseite" (match front.surface with
    | .website => .yes | .unknown => .unknown | .disputed => .disputed | _ => .no),
  named source "Konkrete Webseite ist bezeichnet" front.id]

def Storefront.forFinance (front : Storefront) : Guard := .all [front.website financialWebsiteSource,
  fact financialWebsiteSource "Diese Webseite betrifft Finanzdienstleistungen" front.concernsFinancialServices]

inductive Channel where
  | correction | priorInformation | confirmationDuty | receiptFiction | termsAtConclusion
  deriving BEq, Repr

def Channel.id : Channel → String
  | .correction => "correction" | .priorInformation => "prior-information" | .confirmationDuty => "confirmation-duty"
  | .receiptFiction => "receipt-fiction" | .termsAtConclusion => "contract-terms"

def Channel.label : Channel → String
  | .correction => "Korrekturmittel nach § 312i Abs. 1 Satz 1 Nr. 1"
  | .priorInformation => "Art.-246c-Angaben nach § 312i Abs. 1 Satz 1 Nr. 2"
  | .confirmationDuty => "Empfangsbestätigung nach § 312i Abs. 1 Satz 1 Nr. 3"
  | .receiptFiction => "Abrufregel nach § 312i Abs. 1 Satz 2"
  | .termsAtConclusion => "Abruf und Speicherung der Vertragsbestimmungen nach § 312i Abs. 1 Satz 1 Nr. 4"

structure CommercialAgreement where
  providerIsConsumer : Evidence := .unknown
  validAgreement : Evidence := .unknown
  changedChannels : List Channel := []
  scopeOfAgreementComplete : Evidence := .unknown
  deriving Repr

def CommercialAgreement.changes (agreement : CommercialAgreement) (channel : Channel) : Guard := .all [
  fact agreementSource "Wirksame abweichende Vereinbarung für den bezeichneten Vertrag belegt" agreement.validAgreement,
  fact agreementSource ("Anderslautende Vereinbarung erfasst genau " ++ channel.label)
    (if agreement.changedChannels.contains channel then .yes else absentEvidence agreement.scopeOfAgreementComplete)]

structure ElectronicOffer where
  performance : TransactionKind := .unknown
  serviceCoveredByDDG : Evidence := .unknown
  usedDigitalServiceToConclude : Evidence := .unknown
  exclusiveIndividualCommunication : Evidence := .unknown
  storefront : Storefront := {}
  agreement : CommercialAgreement := {}
  deriving Repr

structure Message where
  id : String
  contractId : String
  sender : String
  recipient : String
  sent : Occurrence
  transmittedElectronically : Evidence := .unknown
  confirmsOrder : String := ""
  ordinaryAvailability : Record Occurrence := {}
  timeOfFirstOrdinaryRetrievability : Evidence := .unknown
  actualAccess : Record Occurrence := {}
  deriving Repr

def Message.direction (message : Message) (contractId expectedSender expectedRecipient : String) : Guard :=
  .check "Elektronische Nachricht ist dem bezeichneten Geschäft, Absender und Empfänger eindeutig zugeordnet"
    (!message.id.isEmpty && message.contractId == contractId && message.sender == expectedSender && message.recipient == expectedRecipient)

def Message.dispatched (message : Message) (asOf : Tick) (source : String) : Guard := .all [
  message.sent.observed asOf "Versand der konkreten elektronischen Nachricht" [source],
  fact source "Konkrete Nachricht ist auf elektronischem Wege übermittelt" message.transmittedElectronically]

def Message.retrievable (message : Message) (asOf : Tick) (source : String) : Guard := .all [
  message.dispatched asOf source,
  fact source "Genau der bezeichnete Empfänger kann diese Nachricht ab der angegebenen Zeit unter gewöhnlichen Umständen abrufen"
    message.timeOfFirstOrdinaryRetrievability,
  message.ordinaryAvailability.guard "Erste Zeitmarke gewöhnlicher Abrufbarkeit" [source] fun event => .all [
    event.observed asOf "Bestellung oder Empfangsbestätigung war gewöhnlich abrufbar" [source],
    .check "Gewöhnliche Abrufbarkeit tritt frühestens mit dem Versand ein" (message.sent.atTime ≤ event.atTime)]]

def Message.received (message : Message) (asOf : Tick) (source : String) : Guard :=
  message.actualAccess.guard "Anderweitig wirksam festgestellter Zugang" [source] fun event => .all [
    event.observed asOf "Rechtlich erheblicher Zugang so festgestellt" [source],
    .check "Zugang frühestens mit Versand" (message.sent.atTime ≤ event.atTime)]

structure Correspondence where
  order : Record Message := {}
  receiptConfirmation : Record Message := {}
  confirmedWithoutUndueDelay : Evidence := .unknown
  deriving Repr

structure TechnicalMeans where
  madeAvailable : Evidence := .unknown
  providedBeforeOrder : Evidence := .unknown
  appropriate : Evidence := .unknown
  effective : Evidence := .unknown
  accessible : Evidence := .unknown
  letsRecogniseInputErrors : Evidence := .unknown
  letsCorrectInputErrors : Evidence := .unknown
  deriving Repr

def TechnicalMeans.meets (means : TechnicalMeans) : Guard := .all [
  fact correctionsSource "Unternehmer stellt technische Mittel tatsächlich bereit" means.madeAvailable,
  fact correctionsSource "Mittel stehen vor Abgabe der Bestellung zur Verfügung" means.providedBeforeOrder,
  fact correctionsSource "Mittel sind angemessen" means.appropriate,
  fact correctionsSource "Mittel sind wirksam" means.effective,
  fact correctionsSource "Mittel sind zugänglich" means.accessible,
  fact correctionsSource "Kunde kann Eingabefehler erkennen" means.letsRecogniseInputErrors,
  fact correctionsSource "Kunde kann Eingabefehler berichtigen" means.letsCorrectInputErrors]

structure ContractTerms where
  whenConcluding : Evidence := .unknown
  termsIncludingGeneralTermsAvailable : Evidence := .unknown
  retrievable : Evidence := .unknown
  storableInReproducibleForm : Evidence := .unknown
  deriving Repr

def ContractTerms.meets (terms : ContractTerms) : Guard := .all [
  fact termsSource "Möglichkeit bei Vertragsschluss verschafft" terms.whenConcluding,
  fact termsSource "Vertragsbestimmungen einschließlich der einschlägigen AGB erfasst"
    terms.termsIncludingGeneralTermsAvailable,
  fact termsSource "Kunde kann diese Vertragsbestimmungen abrufen" terms.retrievable,
  fact termsSource "Kunde kann diese Vertragsbestimmungen in wiedergabefähiger Form speichern" terms.storableInReproducibleForm]

inductive Item where
  | contractSteps | storageAndAvailability | descriptionOfCorrections | languages | codesOfConduct
  | essentialFeatures | totalPrice | personalisedPrice | additionalCosts | subscriptionTotal
  | commercialGuarantee11a | durationAndTermination | minimumCommitment
  deriving BEq, Repr

def Item.label : Item → String
  | .contractSteps => "technische Schritte zum Vertragsschluss (Art. 246c Nr. 1 EGBGB)"
  | .storageAndAvailability => "Speicherung des Vertragstexts und Zugang (Art. 246c Nr. 2 EGBGB)"
  | .descriptionOfCorrections => "Erkennen und Berichtigen von Eingabefehlern (Art. 246c Nr. 3 EGBGB)"
  | .languages => "Vertragssprachen (Art. 246c Nr. 4 EGBGB)"
  | .codesOfConduct => "einschlägige Verhaltenskodizes und elektronischer Zugang (Art. 246c Nr. 5 EGBGB)"
  | .essentialFeatures => "wesentliche Eigenschaften (Art. 246a § 1 Abs. 1 Satz 1 Nr. 1 EGBGB)"
  | .totalPrice => "Gesamtpreis oder Preisberechnung (Art. 246a § 1 Abs. 1 Satz 1 Nr. 5 EGBGB)"
  | .personalisedPrice => "Personalisierung durch automatisierte Entscheidung (Art. 246a § 1 Abs. 1 Satz 1 Nr. 6 EGBGB)"
  | .additionalCosts => "Zusatzkosten (Art. 246a § 1 Abs. 1 Satz 1 Nr. 7 EGBGB)"
  | .subscriptionTotal => "Gesamtkosten bei unbefristetem Vertrag oder Abonnement (Art. 246a § 1 Abs. 1 Satz 1 Nr. 8 EGBGB)"
  | .commercialGuarantee11a => "qualifizierte gewerbliche Haltbarkeitsgarantie (Art. 246a § 1 Abs. 1 Satz 1 Nr. 11a EGBGB)"
  | .durationAndTermination => "Laufzeit oder Kündigungsbedingungen (Art. 246a § 1 Abs. 1 Satz 1 Nr. 14 EGBGB)"
  | .minimumCommitment => "Mindestdauer der Verpflichtungen (Art. 246a § 1 Abs. 1 Satz 1 Nr. 15 EGBGB)"

def Item.art246c : List Item := [.contractSteps, .storageAndAvailability, .descriptionOfCorrections, .languages, .codesOfConduct]
def Item.j2 : List Item := [.essentialFeatures, .totalPrice, .personalisedPrice, .additionalCosts, .subscriptionTotal,
  .commercialGuarantee11a, .durationAndTermination, .minimumCommitment]

def Item.unconditional : Item → Bool
  | .contractSteps | .storageAndAvailability | .descriptionOfCorrections | .languages | .essentialFeatures | .totalPrice => true
  | _ => false

structure AssessedItem where
  item : Item
  requiredHere : Evidence := .unknown
  providedAsRequired : Evidence := .unknown
  deriving Repr

structure Disclosure where
  event : Record Occurrence := {}
  clearAndIntelligible : Evidence := .unknown
  timelyBeforeOrder : Evidence := .unknown
  immediatelyBeforeOrder : Evidence := .unknown
  emphasised : Evidence := .unknown
  items : List AssessedItem := []
  deriving Repr

private def assessedEvidence (values : List Evidence) : Evidence :=
  match values with
  | [] => .unknown | first :: rest => if rest.all (· == first) then first else .disputed

def Disclosure.item (disclosure : Disclosure) (item : Item) (source : String) : Guard :=
  let assessments := disclosure.items.filter (·.item == item)
  let required := if item.unconditional then .yes else assessedEvidence (assessments.map (·.requiredHere))
  let provided := assessedEvidence (assessments.map (·.providedAsRequired))
  .any [.deny (fact source ("Im Regelungsumfang dieses Geschäfts erforderlich sind Angaben über " ++ item.label) required),
    fact source ("Konkrete rechtlich erforderliche Angaben genügen den Anforderungen an " ++ item.label) provided]

def Disclosure.before (disclosure : Disclosure) (order : Record Message) (asOf : Tick) (source : String) : Guard :=
  disclosure.event.guard "Tatsächliche Bereitstellung vor der Bestellung" [source] fun disclosed => .all [
    disclosed.observed asOf "Angaben wurden dem Kunden bereitgestellt" [source],
    order.guard "Abgabe der konkret bezeichneten Bestellung" [source] fun submitted => .all [
      submitted.dispatched asOf source,
      .check "Bereitstellung liegt zeitlich vor der konkreten Abgabe der Bestellung" (disclosed.atTime < submitted.sent.atTime)]]

def Disclosure.qualifies (disclosure : Disclosure) (order : Record Message) (asOf : Tick) (consumerSummary : Bool) : Guard :=
  let (source, items) := if consumerSummary then (summarySource, Item.j2) else (art246cSource, Item.art246c)
  .all [disclosure.before order asOf source,
    fact source "Angaben werden klar und verständlich bereitgestellt" disclosure.clearAndIntelligible,
    if consumerSummary then .all [
      fact source "Angaben stehen unmittelbar vor Abgabe der Bestellung zur Verfügung" disclosure.immediatelyBeforeOrder,
      fact source "Angaben sind in der Bestellsituation hervorgehoben" disclosure.emphasised]
    else fact source "Angaben sind rechtzeitig vor Bestellabgabe mitgeteilt" disclosure.timelyBeforeOrder,
    .all (items.map (fun item => disclosure.item item source))]

structure WebsiteStartDisclosure where
  start : Record Occurrence := {}
  provided : Record Occurrence := {}
  clearAndDistinct : Evidence := .unknown
  tellsWhetherDeliveryRestrictionsExist : Evidence := .unknown
  tellsAcceptedPaymentMethods : Evidence := .unknown
  deriving Repr

def WebsiteStartDisclosure.onTime (disclosure : WebsiteStartDisclosure) (asOf : Tick) : Guard :=
  disclosure.start.guard "Beginn des bezeichneten Bestellvorgangs" [deliverySource, paymentMethodsSource] fun start => .all [
    start.observed asOf "Bestellvorgang begonnen" [deliverySource, paymentMethodsSource],
    disclosure.provided.guard "Angaben zu Lieferbeschränkungen oder Zahlungsmitteln" [deliverySource, paymentMethodsSource] fun given => .all [
      given.observed asOf "Erforderliche Website-Angabe bereitgestellt" [deliverySource, paymentMethodsSource],
      .check "Website-Angabe spätestens bei Beginn des Bestellvorgangs" (given.atTime ≤ start.atTime),
      fact deliverySource "Website-Angaben sind klar und deutlich" disclosure.clearAndDistinct]]

structure Button where
  caption : String
  readable : Evidence := .unknown
  nothingBeyondTheCaption : Evidence := .unknown
  equivalentUnambiguousFormulation : Evidence := .unknown
  deriving Repr

def Button.complies (button : Button) (requiredCaption source : String) : Guard := .all [
  named source "Die tatsächlich verwendete Beschriftung der Schaltfläche ist bestimmt" button.caption,
  fact source "Schaltflächenbeschriftung ist gut lesbar" button.readable,
  fact source "Schaltfläche enthält keine andere Textbeschriftung neben der geprüften Formulierung" button.nothingBeyondTheCaption,
  .any [.check (s!"Schaltfläche trägt die gesetzliche Formulierung „{requiredCaption}“") (button.caption == requiredCaption),
    fact source (s!"Beschriftung „{button.caption}“ ist eine entsprechende eindeutige Formulierung")
      button.equivalentUnambiguousFormulation]]

inductive OrderMethod where
  | button (label : Button) | other | unknown | disputed
  deriving Repr

structure PaymentOrder where
  prospectivelyBindsCustomerToPayment : Evidence := .unknown
  explicitPaymentConfirmationInOrder : Evidence := .unknown
  method : OrderMethod := .unknown
  deriving Repr

def PaymentOrder.explicit (choice : PaymentOrder) : Guard :=
  fact expressPaymentSource "Kunde bestätigt mit genau dieser Bestellung ausdrücklich seine Zahlungspflicht"
    choice.explicitPaymentConfirmationInOrder

def PaymentOrder.buttonCondition (choice : PaymentOrder) : Guard := match choice.method with
  | .button label => label.complies "zahlungspflichtig bestellen" buttonSource
  | .other => .top
  | .unknown => fact buttonSource "Bestellweg und gegebenenfalls geprüfte Schaltfläche" .unknown
  | .disputed => fact buttonSource "Bestellweg und gegebenenfalls geprüfte Schaltfläche" .disputed

structure OtherInfoDuty where
  reference : String := ""
  independentlyApplies : Evidence := .unknown
  deriving Repr

structure Facts where
  scope : ConsumerContractScope.Facts
  change : ContinuingSwitch := {}
  offer : ElectronicOffer := {}
  correspondence : Correspondence := {}
  technicalMeans : TechnicalMeans := {}
  terms : ContractTerms := {}
  article246c : Disclosure := {}
  summary : Disclosure := {}
  websiteStart : WebsiteStartDisclosure := {}
  payment : PaymentOrder := {}
  otherInfo : OtherInfoDuty := {}
  deriving Repr

def Facts.electronic (facts : Facts) : Guard := .all [facts.scope.base, facts.scope.trader,
  fact electronicSource "Vertragsgegenstand ist Warenlieferung oder Erbringung von Dienstleistungen" facts.offer.performance.qualifies,
  fact electronicSource "Eingesetzter Dienst ist digitaler Dienst nach § 1 Abs. 4 Nr. 1 DDG" facts.offer.serviceCoveredByDDG,
  fact electronicSource "Unternehmer setzt gerade diesen Dienst zum Abschluss des bezeichneten Vertrags ein"
    facts.offer.usedDigitalServiceToConclude]

def Facts.individual (facts : Facts) : Guard := fact individuallySource
  "Schluss des bezeichneten Vertrags ausschließlich durch individuelle Kommunikation" facts.offer.exclusiveIndividualCommunication

def Facts.agreementException (facts : Facts) (channel : Channel) : Guard := .all [
  .check "§ 312i Abs. 2 Satz 2 erfasst diesen Kanal" (channel != .termsAtConclusion),
  .deny facts.scope.consumer, .deny (fact agreementSource "Verbrauchereigenschaft auf der anderen Vertragsseite"
    facts.offer.agreement.providerIsConsumer), facts.offer.agreement.changes channel]

def Facts.channel (facts : Facts) (channel : Channel) : Guard :=
  let exception := match channel with
    | .correction | .priorInformation | .confirmationDuty => .any [facts.individual, facts.agreementException channel]
    | .receiptFiction => facts.agreementException channel
    | .termsAtConclusion => .bottom
  .all [facts.electronic, .deny exception]

def Facts.orderDirection (facts : Facts) (message : Message) : Guard :=
  message.direction facts.scope.contract.id facts.scope.contract.customer facts.scope.contract.business

def Facts.confirmationDirection (facts : Facts) (message : Message) (source : String) : Guard := .all [
  message.direction facts.scope.contract.id facts.scope.contract.business facts.scope.contract.customer,
  facts.correspondence.order.guard "Zugehörige Bestellung" [source] fun order => .all [
    facts.orderDirection order, order.dispatched facts.scope.asOf source,
    .check "Empfangsbestätigung gehört zur Bestellung und ist nicht vorher versandt"
      (message.confirmsOrder == order.id && order.sent.atTime ≤ message.sent.atTime)]]

def Facts.orderAccess (facts : Facts) : Guard := .all [facts.channel .receiptFiction,
  facts.correspondence.order.guard "Elektronische Bestellung" [orderAccessSource] fun order =>
    .all [facts.orderDirection order, order.retrievable facts.scope.asOf orderAccessSource]]

def Facts.confirmationAccess (facts : Facts) : Guard := .all [facts.channel .receiptFiction,
  facts.correspondence.receiptConfirmation.guard "Elektronische Empfangsbestätigung" [confirmationAccessSource] fun confirmation =>
    .all [facts.confirmationDirection confirmation confirmationAccessSource,
      confirmation.retrievable facts.scope.asOf confirmationAccessSource]]

def Facts.orderReceived (facts : Facts) : Guard := .any [facts.orderAccess,
  facts.correspondence.order.guard "Anderweitig festgestellter Zugang der konkreten Bestellung" [confirmationSource] fun order => .all [
    facts.orderDirection order, order.dispatched facts.scope.asOf confirmationSource,
    order.received facts.scope.asOf confirmationSource]]

def Facts.mustConfirmOrder (facts : Facts) : Guard := .all [facts.channel .confirmationDuty, facts.orderReceived]

def Facts.confirmedOrder (facts : Facts) : Guard := .all [facts.mustConfirmOrder,
  facts.correspondence.receiptConfirmation.guard "Unternehmer bestätigte den Zugang elektronisch" [confirmationSource] fun confirmation =>
    .all [facts.confirmationDirection confirmation confirmationSource,
      confirmation.dispatched facts.scope.asOf confirmationSource,
      facts.correspondence.order.guard "Ermittelter Zugang der bestätigten Bestellung" [confirmationSource] fun order => .any [
        order.received confirmation.sent.atTime confirmationSource,
        .all [facts.channel .receiptFiction, order.retrievable confirmation.sent.atTime orderAccessSource]],
      fact confirmationSource "Empfangsbestätigung wurde gemessen ab Zugang der Bestellung unverzüglich abgegeben"
        facts.correspondence.confirmedWithoutUndueDelay]]

def Facts.financialException (facts : Facts) : Guard := .any [facts.offer.storefront.forFinance, facts.scope.financeKind.guard]

def Facts.websiteDuty (facts : Facts) : Guard := .all [facts.electronic, facts.offer.storefront.website deliverySource,
  fact deliverySource "Die Webseite bietet Verbrauchern elektronischen Geschäftsverkehr an"
    facts.offer.storefront.offersElectronicOrdersToConsumers,
  .deny facts.scope.travelContract, .deny facts.financialException]

def Facts.paymentBasis (facts : Facts) : Guard := .all [facts.electronic,
  .any [facts.scope.consumer, facts.scope.travelContract],
  fact summarySource "Der beabsichtigte Vertrag verpflichtet den Kunden oder Reisenden bei Zustandekommen zur Zahlung"
    facts.payment.prospectivelyBindsCustomerToPayment]

def Facts.orderMatches (facts : Facts) (source : String) : Guard :=
  facts.correspondence.order.guard "Für die Bewertung maßgebliche Bestellung" [source] fun order => .all [
    facts.orderDirection order, order.dispatched facts.scope.asOf source]

def Facts.specialPaymentScope (facts : Facts) : Guard := .all [facts.paymentBasis, .deny facts.individual]

def Facts.summaryDuty (facts : Facts) : Guard := .all [facts.specialPaymentScope, .deny facts.financialException]

def Facts.paymentCondition (facts : Facts) : Guard := .all [facts.payment.explicit, facts.payment.buttonCondition]

def Facts.formationGuard (facts : Facts) : Guard := .all [facts.specialPaymentScope, facts.orderMatches formationSource]

def Facts.formationBlocked (facts : Facts) : Guard := .all [facts.formationGuard, .deny facts.paymentCondition]

inductive Effect where
  | duty (description : String)
  | fulfilment (description : String)
  | scope (description : String)
  | deemedAccess (description : String)
  | textForm (description : String)
  | obstacleToFormation
  | specialConditionOfFormationFulfilled
  deriving Repr

def Effect.render : Effect → String
  | .duty text | .fulfilment text | .scope text | .deemedAccess text | .textForm text => text
  | .obstacleToFormation => "Wegen fehlender Erfüllung des § 312j Abs. 3 kommt der geprüfte Vertrag nach Absatz 4 nicht zustande"
  | .specialConditionOfFormationFulfilled => "Die besondere Voraussetzung des § 312j Abs. 4 ist für die bezeichnete Bestellung erfüllt"

def Facts.branch (facts : Facts) (id : String) (sources : List String) (effect : Effect) (path : Guard)
    (eventAt : Option Tick := none) (subject : Option String := none) : Branch Effect :=
  ⟨id, sources, subject.getD facts.scope.contract.id, effect, .all [facts.scope.base, path], eventAt⟩

def Facts.changeRules (facts : Facts) : List (Branch Effect) :=
  let change := facts.change
  facts.branch "covered-contract-replacement" [replacementSource]
    (.scope "Beim bezeichneten Verbraucher-Vertragswechsel ist der einschlägige Kündigungs- oder Vollmachtsweg zu prüfen")
    (change.basis facts.scope) ::
  [true, false].flatMap fun cancellation =>
    let (id, source, subject) := if cancellation then ("cancellation", forwardingSource, "Kündigungserklärung des Verbrauchers")
      else ("authorisation", authorisationSource, "Vollmacht zur Kündigung")
    let eventAt := (change.route cancellation).selected.map (·.event.atTime)
    let whenApplies := change.routeGuard facts.scope cancellation
    let form := fun assessment => change.routeGuard facts.scope cancellation assessment
    [facts.branch (id ++ "-text-form-required") [source, textFormSource]
      (.textForm (subject ++ " bedarf beim bezeichneten Vertragswechsel der Textform")) whenApplies eventAt (some change.oldId),
     facts.branch (id ++ "-text-form-met") [source, textFormSource]
      (.textForm ("Textform der " ++ subject ++ " im geprüften Dokument erfüllt")) (form SwitchDeclaration.textForm) eventAt (some change.oldId),
     facts.branch (id ++ "-text-form-defect") [source, textFormSource]
      (.textForm ("Gesetzlich erforderliche Textform der " ++ subject ++ " fehlt"))
      (form (fun declaration => .deny declaration.textForm)) eventAt (some change.oldId)]

def Facts.electronicRules (facts : Facts) : List (Branch Effect) :=
  let order := facts.correspondence.order
  let asOf := facts.scope.asOf
  let orderAccessAt := order.selected.bind (fun message => message.ordinaryAvailability.selected.map (·.atTime))
  let confirmAccessAt := facts.correspondence.receiptConfirmation.selected.bind
    (fun message => message.ordinaryAvailability.selected.map (·.atTime))
  let confirmSentAt := facts.correspondence.receiptConfirmation.selected.map (·.sent.atTime)
  let noIndividual : List Channel := [.correction, .priorInformation, .confirmationDuty]
  [facts.branch "ecommerce-transaction" [electronicSource]
    (.scope "Der bezeichnete Einsatz digitaler Dienste ist ein Vertrag im elektronischen Geschäftsverkehr im Sinne des § 312i Abs. 1")
    facts.electronic,
   facts.branch "provide-error-correction" [correctionsSource]
    (.duty "Unternehmer muss vor Bestellabgabe angemessene, wirksame und zugängliche Mittel zum Erkennen und Berichtigen von Eingabefehlern anbieten")
    (facts.channel .correction),
   facts.branch "error-correction-compliant" [correctionsSource]
    (.fulfilment "Die technische Korrekturmöglichkeit entspricht den geprüften Anforderungen")
    (.all [facts.channel .correction, facts.technicalMeans.meets]),
   facts.branch "provide-article-246c" [art246cSource]
    (.duty "Unternehmer muss die einschlägigen Art.-246c-Angaben rechtzeitig vor Bestellabgabe klar und verständlich mitteilen")
    (facts.channel .priorInformation),
   facts.branch "article-246c-compliant" [art246cSource]
    (.fulfilment "Die Mitteilung der einschlägigen Art.-246c-Angaben erfüllt die geprüften Anforderungen")
    (.all [facts.channel .priorInformation, facts.orderMatches art246cSource, facts.article246c.qualifies order asOf false]),
   facts.branch "confirm-received-order" [confirmationSource]
    (.duty "Unternehmer hat den Zugang der bezeichneten Bestellung unverzüglich auf elektronischem Wege zu bestätigen")
    facts.mustConfirmOrder,
   facts.branch "order-receipt-confirmed" [confirmationSource]
    (.fulfilment "Der Unternehmer hat den Zugang der konkreten Bestellung unverzüglich elektronisch bestätigt")
    facts.confirmedOrder confirmSentAt,
   facts.branch "make-terms-retrievable" [termsSource]
    (.duty "Unternehmer muss bei Vertragsschluss Abruf und Speicherung der Vertragsbestimmungen einschließlich der AGB in wiedergabefähiger Form ermöglichen")
    (facts.channel .termsAtConclusion),
   facts.branch "terms-available-at-conclusion" [termsSource]
    (.fulfilment "Abruf und Speicherung der Vertragsbestimmungen einschließlich AGB bei Vertragsschluss sind im geprüften Umfang belegt")
    (.all [facts.channel .termsAtConclusion, facts.scope.closed, facts.terms.meets]),
   facts.branch "order-deemed-received" [orderAccessSource]
    (.deemedAccess "Bestellung gilt beim Unternehmer ab der belegten gewöhnlichen Abrufbarkeit als zugegangen")
    facts.orderAccess orderAccessAt,
   facts.branch "confirmation-deemed-received" [confirmationAccessSource]
    (.deemedAccess "Empfangsbestätigung gilt beim Kunden ab der belegten gewöhnlichen Abrufbarkeit als zugegangen")
    facts.confirmationAccess confirmAccessAt,
   facts.branch "further-information-duty-unaffected" [otherInfoSource]
    (.scope ("§ 312i lässt die eigenständig belegte weitergehende Informationspflicht nach " ++ facts.otherInfo.reference ++ " unberührt"))
    (.all [facts.electronic, named otherInfoSource "Weitergehende Rechtsgrundlage bezeichnet" facts.otherInfo.reference,
      fact otherInfoSource "Die weitergehende Informationspflicht ist im bezeichneten Fall anderweitig anwendbar"
        facts.otherInfo.independentlyApplies])] ++
  (noIndividual.map fun channel => facts.branch ("individual-excludes-" ++ channel.id) [individuallySource]
    (.scope ("Ausschließlich individuelle Kommunikation sperrt " ++ channel.label)) (.all [facts.electronic, facts.individual])) ++
  ((noIndividual ++ [Channel.receiptFiction]).map fun channel =>
    facts.branch ("business-agreement-excludes-" ++ channel.id) [agreementSource]
      (.scope ("Wirksame abweichende Vereinbarung zwischen Nichtverbrauchern sperrt " ++ channel.label))
      (.all [facts.electronic, facts.agreementException channel]))

def Facts.checkoutRules (facts : Facts) : List (Branch Effect) :=
  let disclosure := facts.websiteStart
  let clearAndOnTime := disclosure.onTime facts.scope.asOf
  let label := facts.payment.method
  let usesButton : Guard := match label with
    | .button _ => .top | .other => .bottom
    | .unknown => fact buttonSource "Bestellung erfolgt über eine Schaltfläche" .unknown
    | .disputed => fact buttonSource "Bestellung erfolgt über eine Schaltfläche" .disputed
  let orderAt := facts.correspondence.order.selected.map (·.sent.atTime)
  [facts.branch "website-delivery-disclosure" [deliverySource]
    (.duty "Bei Beginn des Bestellvorgangs sind Angaben zu bestehenden Lieferbeschränkungen klar und deutlich bereitzustellen")
    facts.websiteDuty,
   facts.branch "website-payment-method-disclosure" [paymentMethodsSource]
    (.duty "Bei Beginn des Bestellvorgangs sind Angaben zu akzeptierten Zahlungsmitteln klar und deutlich bereitzustellen")
    facts.websiteDuty,
   facts.branch "website-delivery-compliant" [deliverySource]
    (.fulfilment "Website-Angabe zu Lieferbeschränkungen ist bei Beginn des Bestellvorgangs belegt")
    (.all [facts.websiteDuty, clearAndOnTime,
      fact deliverySource "Unternehmer hat klar angegeben, ob Lieferbeschränkungen bestehen" disclosure.tellsWhetherDeliveryRestrictionsExist]),
   facts.branch "website-payments-compliant" [paymentMethodsSource]
    (.fulfilment "Website-Angabe zu akzeptierten Zahlungsmitteln ist bei Beginn des Bestellvorgangs belegt")
    (.all [facts.websiteDuty, clearAndOnTime,
      fact paymentMethodsSource "Unternehmer hat die akzeptierten Zahlungsmittel angegeben" disclosure.tellsAcceptedPaymentMethods]),
   facts.branch "summary-required" [summarySource]
    (.duty "Die einschlägigen Art.-246a-Bestellangaben sind unmittelbar vor Bestellabgabe klar, verständlich und hervorgehoben bereitzustellen")
    facts.summaryDuty,
   facts.branch "summary-compliant" [summarySource]
    (.fulfilment "Die einschlägigen Art.-246a-Bestellangaben erfüllen die geprüften Darstellungs- und Zeitpunktanforderungen")
    (.all [facts.summaryDuty, facts.orderMatches summarySource,
      facts.summary.qualifies facts.correspondence.order facts.scope.asOf true]),
   facts.branch "payment-must-be-explicit" [expressPaymentSource]
    (.duty "Die Bestellsituation muss eine ausdrückliche Bestätigung der Zahlungspflicht mit der Bestellung sicherstellen")
    facts.specialPaymentScope,
   facts.branch "payment-button-required-caption" [buttonSource]
    (.duty "Schaltfläche muss gut lesbar und ausschließlich mit „zahlungspflichtig bestellen“ oder einer entsprechenden eindeutigen Formulierung beschriftet sein")
    (.all [facts.specialPaymentScope, usesButton]),
   facts.branch "payment-button-caption-compliant" [buttonSource]
    (.fulfilment "Beschriftung der verwendeten Zahlungsschaltfläche erfüllt die Anforderungen des § 312j Abs. 3 Satz 2")
    (.all [facts.formationGuard, usesButton, facts.payment.buttonCondition]) orderAt,
   facts.branch "special-payment-formation-condition" [formationSource, expressPaymentSource, buttonSource]
    .specialConditionOfFormationFulfilled (.all [facts.formationGuard, facts.paymentCondition]) orderAt,
   facts.branch "formation-blocked" [formationSource, expressPaymentSource, buttonSource]
    .obstacleToFormation facts.formationBlocked orderAt,
   facts.branch "individual-excludes-j2-j4" [individuallyJSource]
    (.scope "Ausschließlich individuelle Kommunikation sperrt § 312j Abs. 2 bis 4")
    (.all [facts.paymentBasis, facts.individual]),
   facts.branch "financial-website-excludes-j-information" [financialWebsiteSource]
    (.scope "Eine Finanzdienstleistungs-Webseite fällt aus den Informationspflichten des § 312j Abs. 1 und 2 heraus")
    (.all [facts.electronic, facts.offer.storefront.forFinance]),
   facts.branch "financial-contract-excludes-j-information" [financialContractSource]
    (.scope "Der Finanzdienstleistungsvertrag fällt aus den Informationspflichten des § 312j Abs. 1 und 2 heraus")
    (.all [facts.electronic, facts.scope.financeKind.guard])]

def Facts.rules (facts : Facts) : List (Branch Effect) :=
  facts.changeRules ++ facts.electronicRules ++ facts.checkoutRules

def Facts.hasFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && rule.supported

def Facts.openFinding (facts : Facts) (id : String) : Bool :=
  facts.rules.any fun rule => rule.id == id && !rule.supported && !rule.guard.established false

theorem formation_obstacle_semantics (facts : Facts) : facts.formationBlocked.established = true ↔
    facts.formationGuard.Holds true ∧ (facts.payment.explicit.Holds false ∨ facts.payment.buttonCondition.Holds false) :=
  Guard.established_iff _ _

theorem electronic_access_has_ordinary_availability (message : Message) (asOf : Tick) (source : String) :
    (message.retrievable asOf source).established = true → message.timeOfFirstOrdinaryRetrievability = .yes := by
  intro supported
  have sem := (Guard.established_iff _ _).mp supported
  exact sem.2.1

namespace Examples

def seen (label : String) (tick : Tick) : Occurrence := ⟨label, tick, .yes⟩
def noted (item : α) : Record α := ⟨some item, .yes⟩
def absent : Record α := { closed := .yes }

def order : Message := {
  id := "Bestellung B", contractId := "Vertrag K", sender := "Kunde K", recipient := "Unternehmen U",
  sent := seen "Bestellung elektronisch versandt" 12, transmittedElectronically := .yes,
  ordinaryAvailability := noted (seen "Bestellung gewöhnlich abrufbar" 13),
  timeOfFirstOrdinaryRetrievability := .yes, actualAccess := absent }

def reception : Message := {
  id := "Empfangsbestätigung F", contractId := "Vertrag K", sender := "Unternehmen U", recipient := "Kunde K",
  sent := seen "Bestätigung elektronisch versandt" 13, transmittedElectronically := .yes, confirmsOrder := order.id,
  ordinaryAvailability := noted (seen "Bestätigung gewöhnlich abrufbar" 14),
  timeOfFirstOrdinaryRetrievability := .yes, actualAccess := absent }

def smallDisclosure (items : List Item) : Disclosure := {
  event := noted (seen "Pflichtangaben angezeigt" 11), clearAndIntelligible := .yes,
  timelyBeforeOrder := .yes, immediatelyBeforeOrder := .yes, emphasised := .yes,
  items := items.map fun item => ⟨item, .yes, .yes⟩ }

def adequateButton : Button := ⟨"zahlungspflichtig bestellen", .yes, .yes, .unknown⟩

def base : Facts := {
  scope := ConsumerContractScope.Examples.base
  offer := {
    performance := .suppliesGoods, serviceCoveredByDDG := .yes, usedDigitalServiceToConclude := .yes,
    exclusiveIndividualCommunication := .no, storefront := ⟨"Bestellseite S", .website, .yes, .no⟩,
    agreement := ⟨.no, .no, [], .yes⟩ }
  correspondence := ⟨noted order, noted reception, .yes⟩
  technicalMeans := ⟨.yes, .yes, .yes, .yes, .yes, .yes, .yes⟩
  terms := ⟨.yes, .yes, .yes, .yes⟩
  article246c := smallDisclosure Item.art246c
  summary := smallDisclosure Item.j2
  websiteStart := ⟨noted (seen "Bestellvorgang begonnen" 9), noted (seen "Startangaben angezeigt" 9), .yes, .yes, .yes⟩
  payment := ⟨.yes, .yes, .button adequateButton⟩
  otherInfo := ⟨"gesondert beurteilte Information nach § 312d BGB", .yes⟩ }

def textEvidence : Form.DeclarationFacts := {
  readable := .yes, declarantNamed := .yes, declarationOnMedium := .yes,
  personallyAddressed := .yes, sufficientlyAccessibleRetention := .yes, unchangedReproduction := .yes }

def changeDeclaration (delegate : Delegate) (evidence : Form.DeclarationFacts) : SwitchDeclaration :=
  ⟨seen "Wechselerklärung" 14, "Kunde K", "Altvertrag A", "Bisheriges Unternehmen V", .yes, .yes, delegate, evidence⟩

def switchContract (cancel : Bool) (declaration : SwitchDeclaration) : Facts := { base with change :=
  ⟨"Altvertrag A", "Bisheriges Unternehmen V", .yes, .yes, .yes, .yes, .yes,
    (if cancel then noted declaration else absent), (if cancel then absent else noted declaration)⟩ }

def cancel : Facts := switchContract true (changeDeclaration (.newEntrepreneur "Unternehmen U") textEvidence)

def authorise : Facts := switchContract false (changeDeclaration (.appointedThirdParty "Dritte D" .yes) textEvidence)

def individual : Facts := { base with offer := { base.offer with exclusiveIndividualCommunication := .yes } }

def businessAgreement (affected : List Channel) (consumer providerConsumer validity : Evidence) : Facts := { base with
  scope := { base.scope with contract := { base.scope.contract with customerStatus := .given consumer } },
  offer := { base.offer with agreement := ⟨providerConsumer, validity, affected, .yes⟩ } }

def withOrder (message : Message) : Facts := { base with correspondence := { base.correspondence with order := noted message } }

def withConfirmation (message : Message) : Facts := { base with
  correspondence := { base.correspondence with receiptConfirmation := noted message } }

def button (label : Button) (confirmed : Evidence := .yes) : Facts :=
  { base with payment := ⟨.yes, confirmed, .button label⟩ }

def dataOnly : Facts := { base with payment := { base.payment with prospectivelyBindsCustomerToPayment := .no } }

def finance : Facts := { base with scope := { base.scope with financeKind := .credit } }

def financeWebsite : Facts := { base with offer := { base.offer with storefront := {
  base.offer.storefront with concernsFinancialServices := .yes } } }

def packageTravel (consumer : Evidence) : Facts := { base with
  scope := ConsumerContractScope.Examples.packageTravel .package651a consumer .no .no
  offer := { base.offer with performance := .providesServices } }

def summaryIncomplete : Facts := { base with summary := { base.summary with
  items := base.summary.items.map fun entry =>
    if entry.item == .commercialGuarantee11a then { entry with providedAsRequired := .no } else entry } }

def missingMandatory (item : Item) (disclosure : Disclosure) : Disclosure := { disclosure with
  items := disclosure.items.map fun entry =>
    if entry.item == item then { entry with requiredHere := .no, providedAsRequired := .no } else entry }

end Examples

open Examples

theorem replacement_distinguishes_cancellation_and_authorisation :
    let unrelated : Facts := { cancel with change := { cancel.change with newIsIntendedToReplaceOld := .no } }
    cancel.hasFinding "cancellation-text-form-met" = true ∧ cancel.hasFinding "authorisation-text-form-required" = false ∧
    authorise.hasFinding "authorisation-text-form-met" = true ∧ authorise.hasFinding "cancellation-text-form-required" = false ∧
    unrelated.hasFinding "cancellation-text-form-required" = false := by decide

theorem text_form_uses_durable_reproduction_not_a_signature :
    cancel.hasFinding "cancellation-text-form-met" = true ∧
    (switchContract true (changeDeclaration (.newEntrepreneur "Unternehmen U")
      { textEvidence with unchangedReproduction := .no })).hasFinding "cancellation-text-form-defect" = true ∧
    (switchContract false (changeDeclaration (.appointedThirdParty "Dritte D" .yes)
      { textEvidence with sufficientlyAccessibleRetention := .unknown })).openFinding "authorisation-text-form-met" = true := by decide

theorem individually_negotiated_keeps_fiction_and_terms :
    (individual.channel .correction).established false = true ∧
    (individual.channel .priorInformation).established false = true ∧
    (individual.channel .confirmationDuty).established false = true ∧
    individual.orderAccess.established = true ∧ individual.confirmationAccess.established = true ∧
    individual.hasFinding "terms-available-at-conclusion" = true := by decide

theorem derogation_requires_both_nonconsumers_and_matching_scope :
    let b2b := businessAgreement [.confirmationDuty, .receiptFiction, .termsAtConclusion] .no .no .yes
    b2b.orderAccess.established false = true ∧ (b2b.channel .confirmationDuty).established false = true ∧
    (b2b.channel .correction).established = true ∧ b2b.hasFinding "terms-available-at-conclusion" = true ∧
    (businessAgreement [.receiptFiction] .yes .no .yes).orderAccess.established = true ∧
    (businessAgreement [.receiptFiction] .no .unknown .yes).openFinding "order-deemed-received" = true ∧
    b2b.hasFinding "further-information-duty-unaffected" = true := by decide

theorem electronic_order_and_confirmation_distinguish_recipients :
    base.orderAccess.established = true ∧ base.confirmationAccess.established = true ∧ base.confirmedOrder.established = true ∧
    (withOrder { order with recipient := "Dritte D" }).orderAccess.established false = true ∧
    (withConfirmation { reception with confirmsOrder := "Fremde Bestellung" }).confirmationAccess.established false = true ∧
    (withOrder { order with timeOfFirstOrdinaryRetrievability := .unknown }).openFinding "order-deemed-received" = true ∧
    (withOrder { order with ordinaryAvailability := noted (seen "Abruf ist erst später möglich" 31) }).orderAccess.established false = true := by decide

theorem both_recognising_and_correcting_are_required :
    let missing : Facts := { base with technicalMeans := { base.technicalMeans with letsCorrectInputErrors := .no } }
    base.hasFinding "error-correction-compliant" = true ∧
    missing.hasFinding "error-correction-compliant" = false := by decide

theorem content_and_timing_of_checkout_information :
    base.hasFinding "article-246c-compliant" = true ∧ base.hasFinding "summary-compliant" = true ∧
    summaryIncomplete.hasFinding "summary-compliant" = false ∧
    summaryIncomplete.hasFinding "special-payment-formation-condition" = true ∧
    dataOnly.hasFinding "website-delivery-disclosure" = true ∧ dataOnly.hasFinding "summary-required" = false := by decide

theorem mandatory_information_cannot_be_marked_irrelevant :
    let wrong : Facts := { base with
      summary := missingMandatory .totalPrice base.summary
      article246c := missingMandatory .contractSteps base.article246c }
    wrong.hasFinding "summary-compliant" = false ∧ wrong.hasFinding "article-246c-compliant" = false := by decide

theorem exact_button_equivalent_and_extra_text :
    base.hasFinding "special-payment-formation-condition" = true ∧
    (button ⟨"Jetzt verbindlich kaufen", .yes, .yes, .yes⟩).hasFinding "special-payment-formation-condition" = true ∧
    (button ⟨"Bestellen", .yes, .yes, .no⟩).formationBlocked.established = true ∧
    (button { adequateButton with nothingBeyondTheCaption := .no }).formationBlocked.established = true ∧
    (button ⟨"Anmelden", .yes, .yes, .unknown⟩).openFinding "formation-blocked" = true ∧
    (button adequateButton .no).formationBlocked.established = true := by decide

theorem financial_exceptions_exclude_information_only :
    let defective : Facts := { finance with payment := { finance.payment with method := .button ⟨"Anmelden", .yes, .yes, .no⟩ } }
    finance.websiteDuty.established false = true ∧ finance.summaryDuty.established false = true ∧
    finance.hasFinding "special-payment-formation-condition" = true ∧
    financeWebsite.summaryDuty.established false = true ∧
    defective.formationBlocked.established = true := by decide

theorem checkout_channels_for_individual_orders_and_travel :
    individual.hasFinding "individual-excludes-j2-j4" = true ∧ individual.websiteDuty.established = true ∧
    individual.specialPaymentScope.established false = true ∧
    (packageTravel .no).websiteDuty.established false = true ∧
    (packageTravel .no).hasFinding "special-payment-formation-condition" = true := by decide

private def exampleCase (id description : String) (facts : Facts) : PackageCase :=
  ⟨"E312-" ++ id, description, facts.rules.map (·.map Effect.render), some facts.scope.asOf, [], []⟩

def package : Package := ⟨"electronic-consumer-contracts", "§§ 312h–312j BGB – Vertragswechsel und elektronischer Vertragsschluss",
  [exampleCase "switch-cancellation" "Der neue Unternehmer soll die vom Verbraucher selbst in Textform abgegebene Kündigung übermitteln." cancel,
   exampleCase "switch-authorisation" "Die vom neuen Unternehmer beauftragte Dritte erhält eine Vollmacht in Textform, die Kündigung gegenüber dem bisherigen Unternehmer zu erklären." authorise,
   exampleCase "switch-no-replacement" "Neues Dauerschuldverhältnis soll den Altvertrag nicht ersetzen." { cancel with change := { cancel.change with newIsIntendedToReplaceOld := .no } },
   exampleCase "switch-other-delegate" "Ein Dritter, den der neue Unternehmer nicht beauftragt hat, soll erklären." (switchContract false (changeDeclaration (.appointedThirdParty "Dritte D" .no) textEvidence)),
   exampleCase "switch-form-defect" "Für die persönlich adressierte Kündigung ist die Möglichkeit unveränderter Wiedergabe ausdrücklich ausgeschlossen." (switchContract true (changeDeclaration (.newEntrepreneur "Unternehmen U") { textEvidence with unchangedReproduction := .no })),
   exampleCase "switch-form-open" "Die Speicherbarkeit der erteilten Vollmacht über einen für ihren Zweck angemessenen Zeitraum bleibt offen." (switchContract false (changeDeclaration (.appointedThirdParty "Dritte D" .yes) { textEvidence with sufficientlyAccessibleRetention := .unknown })),
   exampleCase "checkout-standard" "Verbraucherbestellung für entgeltliche Ware über einen rechtlich eingeordneten digitalen Dienst. Elektronische Nachrichten, alle Informationspositionen und eindeutig beschriftete Schaltfläche belegt." base,
   exampleCase "checkout-nondigital" "Verwendung eines digitalen Dienstes im Sinne des DDG wurde ausgeschlossen." { base with offer := { base.offer with serviceCoveredByDDG := .no } },
   exampleCase "checkout-ddg-open" "Zuordnung der Leistungserbringung zu einem digitalen Dienst im Sinne des DDG ist offen." { base with offer := { base.offer with serviceCoveredByDDG := .unknown } },
   exampleCase "checkout-correction-missing" "Der Kunde kann Eingabefehler erkennen, aber vor Abgabe der Bestellung nicht berichtigen." { base with technicalMeans := { base.technicalMeans with letsCorrectInputErrors := .no } },
   exampleCase "article-246c-missing" "Schritte zum Vertragsschluss wurden nicht erklärt. Die Eingabe behandelt diese zwingende Information irrtümlich als entbehrlich." { base with article246c := missingMandatory .contractSteps base.article246c },
   exampleCase "individual" "Der Vertrag wird ausschließlich durch individuelle Kommunikation geschlossen. Gewöhnliche Abrufbarkeit und speicherbare Bedingungen sind belegt." individual,
   exampleCase "nonconsumer-agreement" "Zwei Nichtverbraucher vereinbaren wirksam abweichende Empfangspflichten. Die Speicherung der Vertragsbedingungen ist eigenständig geprüft." (businessAgreement [.confirmationDuty, .receiptFiction] .no .no .yes),
   exampleCase "nonconsumer-terms-untouched" "Abweichende Vereinbarung bezeichnet sogar den Abruf von Vertragsbedingungen. § 312i Abs. 2 Satz 2 erfasst diesen Kanal nicht." (businessAgreement [.termsAtConclusion] .no .no .yes),
   exampleCase "consumer-agreement" "Ein Verbraucher ist Vertragspartner der abweichenden Vereinbarung." (businessAgreement [.receiptFiction] .yes .no .yes),
   exampleCase "provider-status-open" "Verbraucherstatus der anderen Partei bleibt offen. Abweichung vom gesetzlichen Abrufmaßstab ist vereinbart." (businessAgreement [.receiptFiction] .no .unknown .yes),
   exampleCase "order-right-recipient" "Bestellung kann das Unternehmen ab der bezeichneten Zeit unter gewöhnlichen Umständen abrufen." base,
   exampleCase "order-wrong-recipient" "Die übermittelte elektronische Nachricht war an eine andere Person gerichtet." (withOrder { order with recipient := "Andere Gesellschaft" }),
   exampleCase "order-retrieval-open" "Versand der Bestellung ist belegt. Gewöhnliche Abrufbarkeit für den Empfänger bleibt offen." (withOrder { order with timeOfFirstOrdinaryRetrievability := .unknown }),
   exampleCase "order-retrieval-future" "Die erste gewöhnliche Abrufbarkeit liegt nach dem Bewertungszeitpunkt." (withOrder { order with ordinaryAvailability := noted (seen "Gewöhnlich abrufbar" 31) }),
   exampleCase "wrong-confirmation" "Tatsächlich versandte Empfangsbestätigung betrifft eine andere Bestellung." (withConfirmation { reception with confirmsOrder := "Fremde Bestellung" }),
   exampleCase "late-confirmation" "Unternehmer bestätigt den Zugang elektronisch. Unverzüglichkeit ist ausdrücklich verneint." { base with correspondence := { base.correspondence with confirmedWithoutUndueDelay := .no } },
   exampleCase "terms-not-storable" "Vertragsbestimmungen können bei Abschluss gelesen, aber nicht in wiedergabefähiger Form gespeichert werden." { base with terms := { base.terms with storableInReproducibleForm := .no } },
   exampleCase "data-only" "Vertrag ohne Zahlungspflicht auf einer Verbraucherbestellseite. Angaben beim Beginn bleiben nach eigener Regel zu prüfen." dataOnly,
   exampleCase "website-late" "Angaben zu Lieferbeschränkungen und Zahlungsmitteln erscheinen erst nach Beginn des Bestellvorgangs." { base with websiteStart := { base.websiteStart with provided := noted (seen "Startangaben verspätet" 10) } },
   exampleCase "summary-guarantee-missing" "Die qualifizierte Haltbarkeitsgarantie nach Art. 246a § 1 Abs. 1 Satz 1 Nr. 11a ist einschlägig, aber nicht angezeigt. Zahlungsschaltfläche erfüllt ihre eigene Anforderung." summaryIncomplete,
   exampleCase "summary-price-required" "Der Gesamtpreis fehlt. Eine Dateneingabe kennzeichnet ihn irrtümlich als nicht erforderlich." { base with summary := missingMandatory .totalPrice base.summary },
   exampleCase "summary-too-early" "Die Angaben lagen vor, aber nicht unmittelbar vor Abgabe der Bestellung." { base with summary := { base.summary with immediatelyBeforeOrder := .no } },
   exampleCase "button-exact" "Gut lesbare Schaltfläche trägt ausschließlich die gesetzliche Beschriftung." (button adequateButton),
   exampleCase "button-equivalent" "Die Beschriftung „Jetzt verbindlich kaufen“ wird für die Bestellsituation ausdrücklich als eindeutige Entsprechung beurteilt." (button ⟨"Jetzt verbindlich kaufen", .yes, .yes, .yes⟩),
   exampleCase "button-ambiguous" "„Bestellen“ wird für diesen Fall als nicht ausreichend eindeutig über die Zahlungspflicht beurteilt." (button ⟨"Bestellen", .yes, .yes, .no⟩),
   exampleCase "button-extra-text" "Neben dem passenden Wortlaut trägt die Schaltfläche zusätzlichen Text." (button { adequateButton with nothingBeyondTheCaption := .no }),
   exampleCase "button-unreadable" "Die richtige Wortfolge auf der Schaltfläche ist nicht gut lesbar." (button { adequateButton with readable := .no }),
   exampleCase "button-open" "Rechtliche Eindeutigkeit von „Anmelden“ bleibt offen." (button ⟨"Anmelden", .yes, .yes, .unknown⟩),
   exampleCase "button-no-explicit-confirmation" "Beschriftung genügt. Die konkrete Bestellung bestätigt jedoch ausdrücklich keine Zahlungspflicht." (button adequateButton .no),
   exampleCase "payment-without-button" "Bestellung ohne Schaltfläche bestätigt die Zahlungspflicht auf anderem elektronischen Weg ausdrücklich." { base with payment := { base.payment with method := .other } },
   exampleCase "financial-contract" "Elektronischer Finanzdienstleistungsvertrag mit Zahlungspflicht. Spezielle Bestellinformation und Zahlungsbestätigung getrennt." finance,
   exampleCase "financial-website" "Betroffene Webseite betrifft Finanzdienstleistungen. Der konkrete Zahlungsbestellvorgang erfüllt die eigene Abschlussbedingung." financeWebsite,
   exampleCase "finance-defective-button" "Trotz fehlender Informationspflicht nach § 312j Abs. 2 ist die Beschriftung im Finanzvertrag für die Abschlussbedingung relevant." { finance with payment := { finance.payment with method := .button ⟨"Anmelden", .yes, .yes, .no⟩ } },
   exampleCase "travel-nonconsumer" "Entgeltlicher Abschluss des bezeichneten Pauschalreisevertrags mit Nichtverbraucher über elektronischen Bestellweg." (packageTravel .no)]⟩

end GermanLegalLean.BGB.ElectronicConsumerContracts
